/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BooleanSupplier;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Proposes new candidate invariants for the next round of Houdini ({@link InductivenessChecker}), from the candidates it
 * rejected and from the property. This is the abductive invariant generation of Dillig, Dillig, Li and McMillan
 * (OOPSLA 2013), with two differences: the search does not start with {@code true} but with the interpolant sequences
 * of trace abstraction ({@link InterpolantGuess}), and Houdini takes the place of their backtracking. Several
 * alternatives are proposed at once, and Houdini keeps whatever is inductive together.
 * <ul>
 * <li><b>Repair</b>: a conjunct {@code c} at a location that Houdini rejected is strengthened at every pc value
 * {@code n} with a step into one of its pc values {@code m}: the abducts of {@code known(n) ∧ guess(n) ∧ ψ ⊨ (T(n→m) ⇒
 * c')}, see {@link TransitionAbducer}, with the interpolant of the guess {@code c} came from. They are proposed
 * together with {@code c}, so that Houdini checks them together. An abduct is repaired in turn, up to a depth, which
 * plays the role of the bound on strengthenings that Dillig et al. need for termination. If a step from INIT can
 * violate {@code c}, nothing can repair it, and it is not tried.
 * <li><b>Safety</b>: at every pc value {@code n} with a step into FINAL, the abducts of {@code known(n) ∧ guess(n) ∧ ψ
 * ⊨ ¬T(n→FINAL)}, i.e. of what keeps the error out of reach for one more step.
 * <li><b>Equality splitting</b>: a rejected {@code a = b} is proposed again as {@code a <= b} and {@code a >= b}, see
 * {@link EqualitySplitter}.
 * </ul>
 * <b>Termination</b>: every abduction is done at most once, for a candidate, a guess and a step (or a guess and a step
 * into FINAL), with the invariants known at that time. Interpolant sequences are finite, each abduction has finitely
 * many abducts ({@code AbductEnumerator}) and the depth is bounded, so the candidates and the abductions are finite.
 * <p>
 * <b>Scheduling</b>: the abductions are a work list, done in {@link #next} one at a time, so that the supplier checks
 * the interpolants with Houdini first and abduces only when nothing else waits. A single abduction is not interrupted.
 * <p>
 * Only the supplier's thread may use it.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
final class CandidateStrengthener {

	/** The id of no guess, when a conjunct is repaired without one. */
	private static final int NO_GUESS = -1;

	private record Candidate(IcfgLocation location, Term term) {
	}

	/** Abduce at {@code source} what {@code candidate} needs after the step from {@code source} to {@code target}. */
	private record Repair(Candidate candidate, InterpolantGuess guess, int source, int target) {
	}

	/** Abduce at {@code source} what keeps the step from {@code source} into FINAL from being taken. */
	private record Safety(InterpolantGuess guess, int source) {
	}

	private final ILogger mLogger;
	private final Script mScript;
	private final InductivenessChecker mChecker;
	private final TransitionAbducer mAbducer;
	private final int mMaxDepth;

	private final Map<Candidate, Deque<InterpolantGuess>> mGuessesOf = new HashMap<>();
	// How many abductions away from a conjunct of a guess (0) a candidate is; absent means 0.
	private final Map<Candidate, Integer> mDepth = new HashMap<>();
	private final Set<Candidate> mSplit = new HashSet<>();
	// Whether no step from INIT can violate the candidate.
	private final Map<Candidate, Boolean> mInitiation = new HashMap<>();
	// The abductions queued so far: (candidate, guess id, source, target) and (guess id, source) of the steps into FINAL
	private final Set<List<Object>> mRepaired = new HashSet<>();
	private final Set<List<Integer>> mSafetyDone = new HashSet<>();

	// The work not done yet: the halves of split equalities, then the repairs, then the safety abductions.
	private final Map<IcfgLocation, Set<Term>> mPendingSplits = new LinkedHashMap<>();
	private final Deque<Repair> mRepairs = new ArrayDeque<>();
	private final Deque<Safety> mSafety = new ArrayDeque<>();

	private int mAbductions;
	private int mAbducts;
	private int mSplits;

	/**
	 * Queues the safety abductions without a guess at every pc value with a step into FINAL: Dillig et al. start with
	 * {@code true}, and so does a location that no interpolant sequence visits.
	 */
	CandidateStrengthener(final ILogger logger, final Script script, final InductivenessChecker checker,
			final TransitionAbducer abducer, final int maxDepth) {
		mLogger = logger;
		mScript = script;
		mChecker = checker;
		mAbducer = abducer;
		mMaxDepth = maxDepth;
		queueSafety(null);
	}

	/**
	 * Remembers an interpolant sequence as the guess its conjuncts are repaired with, and queues the safety abductions
	 * at its locations, with its interpolants as context.
	 */
	void addGuess(final InterpolantGuess guess) {
		for (final Map.Entry<IcfgLocation, Term> entry : guess.interpolantAt().entrySet()) {
			for (final Term conjunct : SmtUtils.getConjuncts(entry.getValue())) {
				remember(mGuessesOf.computeIfAbsent(new Candidate(entry.getKey(), conjunct), x -> new ArrayDeque<>()),
						guess);
			}
		}
		queueSafety(guess);
	}

	/**
	 * Queues the work for candidates Houdini rejected: the halves of an equality at once (no solver involved), the
	 * repairs for the next calls of {@link #next}.
	 *
	 * @param rejected
	 *            the candidates Houdini just rejected, per location
	 */
	void rejected(final Map<IcfgLocation, Set<Term>> rejected) {
		for (final Map.Entry<IcfgLocation, Set<Term>> entry : rejected.entrySet()) {
			for (final Term term : entry.getValue()) {
				final Candidate candidate = new Candidate(entry.getKey(), term);
				split(candidate);
				queueRepairs(candidate);
			}
		}
	}

	/** @return true if some work is queued, see {@link #next} */
	boolean hasWork() {
		return !mPendingSplits.isEmpty() || !mRepairs.isEmpty() || !mSafety.isEmpty();
	}

	/**
	 * Does queued work, one abduction at a time, the repairs before the safety abductions, until it has new candidates
	 * for Houdini, nothing is left, or {@code yield} says that something else must come first. At least one abduction
	 * is done if one is queued, so that the work goes on even if {@code yield} always says so. Work that is not done
	 * stays queued.
	 *
	 * @param known
	 *            the invariants known so far, per location
	 * @param yield
	 *            asked before every abduction but the first
	 * @return new candidates per location, for the next round of Houdini; with a repaired candidate again
	 */
	Map<IcfgLocation, Set<Term>> next(final Map<IcfgLocation, Set<Term>> known, final BooleanSupplier yield) {
		final int abductions = mAbductions;
		final int abducts = mAbducts;
		final Map<IcfgLocation, Set<Term>> result = new LinkedHashMap<>();
		mPendingSplits.forEach((location, terms) -> terms.forEach(term -> propose(result, known, location, term,
				depthOf(new Candidate(location, term)), mGuessesOf.get(new Candidate(location, term)))));
		mPendingSplits.clear();
		// The halves of an equality are no abducts, they are counted as splits.
		mAbducts = abducts;
		boolean first = true;
		while (result.isEmpty() && (first || !yield.getAsBoolean())) {
			if (!mRepairs.isEmpty()) {
				repair(mRepairs.poll(), known, result);
			} else if (!mSafety.isEmpty()) {
				safety(mSafety.poll(), known, result);
			} else {
				break;
			}
			first = false;
		}
		if (mAbducts > abducts) {
			mLogger.info("InvariantSupplier: abduction, %d step quer(ies), %d new candidate(s), %d repair(s) and %d "
					+ "safety abduction(s) queued", mAbductions - abductions, mAbducts - abducts, mRepairs.size(),
					mSafety.size());
		}
		return result;
	}

	/** @return the statistics so far, for the log */
	String getStatistics() {
		return String.format("%d split(s), %d step quer(ies), %d of them out of time, %d new candidate(s)", mSplits,
				mAbductions, mAbducer.getTimeouts(), mAbducts);
	}

	private void split(final Candidate candidate) {
		if (!mSplit.add(candidate)) {
			return;
		}
		final List<Term> halves = EqualitySplitter.split(mScript, candidate.term());
		if (halves.isEmpty()) {
			return;
		}
		mSplits++;
		for (final Term half : halves) {
			final Candidate halfCandidate = new Candidate(candidate.location(), half);
			mDepth.merge(halfCandidate, depthOf(candidate), Math::min);
			final Deque<InterpolantGuess> guesses = mGuessesOf.get(candidate);
			if (guesses != null) {
				guesses.forEach(guess -> remember(
						mGuessesOf.computeIfAbsent(halfCandidate, x -> new ArrayDeque<>()), guess));
			}
			mPendingSplits.computeIfAbsent(candidate.location(), x -> new LinkedHashSet<>()).add(half);
		}
	}

	private void queueRepairs(final Candidate candidate) {
		if (depthOf(candidate) >= mMaxDepth || !TransitionAbducer.isSupported(candidate.term())) {
			return;
		}
		final List<InterpolantGuess> guesses = new ArrayList<>(
				mGuessesOf.getOrDefault(candidate, new ArrayDeque<>()));
		if (guesses.isEmpty()) {
			guesses.add(null);
		}
		for (final InterpolantGuess guess : guesses) {
			for (final int target : mChecker.nodesOf(candidate.location())) {
				for (final int source : mAbducer.predecessors(target)) {
					if (mChecker.locationOf(source) == null) {
						// INIT, whose abduct cannot hold, see holdsInitially
						continue;
					}
					if (mRepaired.add(List.of(candidate, guess == null ? NO_GUESS : guess.id(), source, target))) {
						mRepairs.add(new Repair(candidate, guess, source, target));
					}
				}
			}
		}
	}

	private void queueSafety(final InterpolantGuess guess) {
		for (final int source : mAbducer.predecessors(PcTransitionSystem.FINAL)) {
			final IcfgLocation location = mChecker.locationOf(source);
			if (location == null) {
				// INIT: an error within the first step, which no invariant can exclude
				continue;
			}
			if (guess != null && !guess.interpolantAt().containsKey(location)) {
				continue;
			}
			if (mSafetyDone.add(List.of(guess == null ? NO_GUESS : guess.id(), source))) {
				mSafety.add(new Safety(guess, source));
			}
		}
	}

	private void repair(final Repair item, final Map<IcfgLocation, Set<Term>> known,
			final Map<IcfgLocation, Set<Term>> result) {
		final Candidate candidate = item.candidate();
		if (!holdsInitially(candidate) || !mAbducer.supports(item.source(), item.target())) {
			return;
		}
		mAbductions++;
		final IcfgLocation sourceLocation = mChecker.locationOf(item.source());
		final Term context = context(known, sourceLocation, item.guess());
		boolean repaired = false;
		for (final Term abduct : mAbducer.abduce(item.source(), item.target(), context, candidate.term())) {
			repaired |= propose(result, known, sourceLocation, abduct, depthOf(candidate) + 1,
					item.guess() == null ? null : List.of(item.guess()));
		}
		if (repaired) {
			// Proposed again, so that Houdini checks it together with what it needs.
			result.computeIfAbsent(candidate.location(), x -> new LinkedHashSet<>()).add(candidate.term());
		}
	}

	private void safety(final Safety item, final Map<IcfgLocation, Set<Term>> known,
			final Map<IcfgLocation, Set<Term>> result) {
		if (!mAbducer.supports(item.source(), PcTransitionSystem.FINAL)) {
			return;
		}
		mAbductions++;
		final IcfgLocation location = mChecker.locationOf(item.source());
		final Term context = context(known, location, item.guess());
		for (final Term abduct : mAbducer.abduce(item.source(), PcTransitionSystem.FINAL, context,
				mScript.term("false"))) {
			propose(result, known, location, abduct, 0, item.guess() == null ? null : List.of(item.guess()));
		}
	}

	/**
	 * Whether no step from INIT into a pc value of the candidate's location can violate it. If one can, no abduct can
	 * help, since nothing holds at INIT.
	 */
	private boolean holdsInitially(final Candidate candidate) {
		final Boolean known = mInitiation.get(candidate);
		if (known != null) {
			return known;
		}
		boolean holds = true;
		for (final int target : mChecker.nodesOf(candidate.location())) {
			if (mAbducer.predecessors(target).contains(PcTransitionSystem.INIT)) {
				mAbductions++;
				if (!mAbducer.establishes(PcTransitionSystem.INIT, target, candidate.term())) {
					holds = false;
					break;
				}
			}
		}
		mInitiation.put(candidate, holds);
		return holds;
	}

	/**
	 * The context of an abduction at {@code location}: the invariants known there and the interpolant of the guess,
	 * as far as they are arithmetic over the variables of the system. Leaving out a part only makes the context weaker,
	 * which no abduct depends on: every one is checked by Houdini.
	 */
	private Term context(final Map<IcfgLocation, Set<Term>> known, final IcfgLocation location,
			final InterpolantGuess guess) {
		final List<Term> conjuncts = new ArrayList<>();
		for (final Term invariant : known.getOrDefault(location, Collections.emptySet())) {
			addToContext(conjuncts, invariant);
		}
		if (guess != null) {
			final Term interpolant = guess.interpolantAt().get(location);
			if (interpolant != null) {
				for (final Term conjunct : SmtUtils.getConjuncts(interpolant)) {
					addToContext(conjuncts, conjunct);
				}
			}
		}
		return SmtUtils.and(mScript, conjuncts);
	}

	private void addToContext(final List<Term> conjuncts, final Term conjunct) {
		if (TransitionAbducer.isSupported(conjunct) && mChecker.isExpressible(conjunct)) {
			conjuncts.add(conjunct);
		}
	}

	/**
	 * Adds the conjuncts of {@code abduct} that are new and small enough to {@code result}.
	 *
	 * @param guesses
	 *            the guesses the new candidates are repaired with in turn, or null
	 * @return true if one was added
	 */
	private boolean propose(final Map<IcfgLocation, Set<Term>> result, final Map<IcfgLocation, Set<Term>> known,
			final IcfgLocation location, final Term abduct, final int depth, final Iterable<InterpolantGuess> guesses) {
		boolean added = false;
		final Set<Term> knownHere = known.getOrDefault(location, Collections.emptySet());
		for (final Term conjunct : SmtUtils.getConjuncts(abduct)) {
			if (SmtUtils.isTrueLiteral(conjunct) || SmtUtils.isFalseLiteral(conjunct) || knownHere.contains(conjunct)
					|| !mChecker.isExpressible(conjunct)) {
				continue;
			}
			final Candidate candidate = new Candidate(location, conjunct);
			mDepth.merge(candidate, depth, Math::min);
			if (guesses != null) {
				final Deque<InterpolantGuess> remembered =
						mGuessesOf.computeIfAbsent(candidate, x -> new ArrayDeque<>());
				for (final InterpolantGuess guess : guesses) {
					remember(remembered, guess);
				}
			}
			if (result.computeIfAbsent(location, x -> new LinkedHashSet<>()).add(conjunct)) {
				mAbducts++;
				added = true;
			}
		}
		return added;
	}

	private int depthOf(final Candidate candidate) {
		return mDepth.getOrDefault(candidate, 0);
	}

	/** Puts {@code guess} first, unless it is there. */
	private static void remember(final Deque<InterpolantGuess> guesses, final InterpolantGuess guess) {
		if (!guesses.contains(guess)) {
			guesses.addFirst(guess);
		}
	}
}
