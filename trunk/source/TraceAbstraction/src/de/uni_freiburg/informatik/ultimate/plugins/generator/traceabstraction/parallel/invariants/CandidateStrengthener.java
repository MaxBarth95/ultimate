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
 * Only the supplier's thread may use it.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
final class CandidateStrengthener {

	/** The id of no guess, when a conjunct is repaired without one. */
	private static final int NO_GUESS = -1;

	private record Candidate(IcfgLocation location, Term term) {
	}

	private final ILogger mLogger;
	private final Script mScript;
	private final InductivenessChecker mChecker;
	private final TransitionAbducer mAbducer;
	private final int mMaxDepth;

	private final Map<Candidate, Deque<InterpolantGuess>> mGuessesOf = new HashMap<>();
	private final Map<IcfgLocation, Deque<InterpolantGuess>> mGuessesAt = new HashMap<>();
	// How many abductions away from a conjunct of a guess (0) a candidate is; absent means 0.
	private final Map<Candidate, Integer> mDepth = new HashMap<>();
	private final Set<Candidate> mSplit = new HashSet<>();
	// Whether no step from INIT can violate the candidate.
	private final Map<Candidate, Boolean> mInitiation = new HashMap<>();
	// The abductions done: (candidate, guess id, source, target) and (guess id, source) of the steps into FINAL
	private final Set<List<Object>> mRepaired = new HashSet<>();
	private final Set<List<Integer>> mSafetyDone = new HashSet<>();

	private int mAbductions;
	private int mAbducts;
	private int mSplits;

	CandidateStrengthener(final ILogger logger, final Script script, final InductivenessChecker checker,
			final TransitionAbducer abducer, final int maxDepth) {
		mLogger = logger;
		mScript = script;
		mChecker = checker;
		mAbducer = abducer;
		mMaxDepth = maxDepth;
	}

	/**
	 * Remembers an interpolant sequence as the guess its conjuncts are repaired with, and as the context of the safety
	 * abduction at its locations.
	 */
	void addGuess(final InterpolantGuess guess) {
		for (final Map.Entry<IcfgLocation, Term> entry : guess.interpolantAt().entrySet()) {
			remember(mGuessesAt.computeIfAbsent(entry.getKey(), x -> new ArrayDeque<>()), guess);
			for (final Term conjunct : SmtUtils.getConjuncts(entry.getValue())) {
				remember(mGuessesOf.computeIfAbsent(new Candidate(entry.getKey(), conjunct), x -> new ArrayDeque<>()),
						guess);
			}
		}
	}

	/**
	 * @param rejected
	 *            the candidates Houdini just rejected, per location
	 * @param known
	 *            the invariants known so far, per location
	 * @return new candidates per location, for the next round of Houdini; the repaired candidates among them again
	 */
	Map<IcfgLocation, Set<Term>> strengthen(final Map<IcfgLocation, Set<Term>> rejected,
			final Map<IcfgLocation, Set<Term>> known) {
		final int abductions = mAbductions;
		final int abducts = mAbducts;
		final int splits = mSplits;
		final Map<IcfgLocation, Set<Term>> result = new LinkedHashMap<>();
		final List<Candidate> candidates = new ArrayList<>();
		rejected.forEach((location, terms) -> terms.forEach(term -> candidates.add(new Candidate(location, term))));
		for (final Candidate candidate : candidates) {
			split(candidate, known, result);
		}
		for (final Candidate candidate : candidates) {
			repair(candidate, known, result);
		}
		safety(known, result);
		if (mAbductions > abductions || mSplits > splits) {
			mLogger.info("InvariantSupplier: abduction, %d split(s), %d step quer(ies), %d new candidate(s)",
					mSplits - splits, mAbductions - abductions, mAbducts - abducts);
		}
		return result;
	}

	/** @return the statistics so far, for the log */
	String getStatistics() {
		return String.format("%d split(s), %d step quer(ies), %d new candidate(s)", mSplits, mAbductions, mAbducts);
	}

	private void split(final Candidate candidate, final Map<IcfgLocation, Set<Term>> known,
			final Map<IcfgLocation, Set<Term>> result) {
		if (!mSplit.add(candidate)) {
			return;
		}
		final List<Term> halves = EqualitySplitter.split(mScript, candidate.term());
		if (halves.isEmpty()) {
			return;
		}
		mSplits++;
		for (final Term half : halves) {
			propose(result, known, candidate.location(), half, depthOf(candidate), mGuessesOf.get(candidate));
		}
	}

	private void repair(final Candidate candidate, final Map<IcfgLocation, Set<Term>> known,
			final Map<IcfgLocation, Set<Term>> result) {
		if (depthOf(candidate) >= mMaxDepth || !TransitionAbducer.isArithmetic(candidate.term())
				|| !holdsInitially(candidate)) {
			return;
		}
		final List<InterpolantGuess> guesses = new ArrayList<>(
				mGuessesOf.getOrDefault(candidate, new ArrayDeque<>()));
		if (guesses.isEmpty()) {
			guesses.add(null);
		}
		boolean repaired = false;
		for (final InterpolantGuess guess : guesses) {
			for (final int target : mChecker.nodesOf(candidate.location())) {
				for (final int source : mAbducer.predecessors(target)) {
					final IcfgLocation sourceLocation = mChecker.locationOf(source);
					if (sourceLocation == null) {
						// INIT, whose abduct cannot hold, see holdsInitially
						continue;
					}
					final List<Object> key =
							List.of(candidate, guess == null ? NO_GUESS : guess.id(), source, target);
					if (!mRepaired.add(key)) {
						continue;
					}
					mAbductions++;
					final Term context = context(known, sourceLocation, guess);
					for (final Term abduct : mAbducer.abduce(source, target, context, candidate.term())) {
						repaired |= propose(result, known, sourceLocation, abduct, depthOf(candidate) + 1,
								guess == null ? null : List.of(guess));
					}
				}
			}
		}
		if (repaired) {
			result.computeIfAbsent(candidate.location(), x -> new LinkedHashSet<>()).add(candidate.term());
		}
	}

	private void safety(final Map<IcfgLocation, Set<Term>> known, final Map<IcfgLocation, Set<Term>> result) {
		final Term falseTerm = mScript.term("false");
		for (final int source : mAbducer.predecessors(PcTransitionSystem.FINAL)) {
			final IcfgLocation location = mChecker.locationOf(source);
			if (location == null) {
				// INIT: an error within the first step, which no invariant can exclude
				continue;
			}
			final List<InterpolantGuess> guesses = new ArrayList<>(
					mGuessesAt.getOrDefault(location, new ArrayDeque<>()));
			if (guesses.isEmpty()) {
				// No sequence visits this location: start with what is known, as Dillig et al. start with true.
				guesses.add(null);
			}
			for (final InterpolantGuess guess : guesses) {
				if (!mSafetyDone.add(List.of(guess == null ? NO_GUESS : guess.id(), source))) {
					continue;
				}
				mAbductions++;
				final Term context = context(known, location, guess);
				for (final Term abduct : mAbducer.abduce(source, PcTransitionSystem.FINAL, context, falseTerm)) {
					propose(result, known, location, abduct, 0, guess == null ? null : List.of(guess));
				}
			}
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
		if (TransitionAbducer.isArithmetic(conjunct) && mChecker.isExpressible(conjunct)) {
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
