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

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.BlockingQueue;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.TimeoutException;
import java.util.function.BooleanSupplier;

import de.uni_freiburg.informatik.ultimate.automata.IAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.INestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IProgressMonitorService;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.ArrayElementCandidates;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.KInduction;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.CallNode;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.TransferrerWithVariableCache;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.ISLPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.TermTransferrer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.TermClassifier;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.ParallelNwaCegarLoop;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.WorkerThreadResult;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.WorkerThreadResult.WorkerType;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants.InvariantMessage.InterpolantSequence;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants.InvariantMessage.TrustedInvariants;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants.InvariantSubscription.RunningQuery;

/**
 * Collects invariants for the workers of {@link ParallelNwaCegarLoop}, on a thread of its own.
 * <p>
 * <b>Incoming</b>: producers {@link IInvariantSink#submit} messages without waiting. {@link TrustedInvariants} (the
 * fixpoint of abstract interpretation) are taken as they are. An {@link InterpolantSequence} (the interpolants of an
 * infeasible trace) only yields candidates: every conjunct of an interpolant at a loop head or waypoint of the program.
 * {@link InductivenessChecker} keeps the ones that are inductive relative to everything known so far, on the same
 * {@link KInduction} transition system of the initial abstraction.
 * <p>
 * <b>Outgoing</b>: every {@link #subscribe subscriber} gets its own channel. Whenever the invariant of a location got
 * stronger, it receives the location's whole current invariant, the conjunction of all trusted and all proven
 * conjuncts. A candidate that was not inductive is kept (up to {@link #MAX_RETRY_POOL}) and tried again once more is
 * known, since a new invariant may be exactly what it was missing.
 * <p>
 * <b>Probation</b>: if enabled, the supplier watches the queries of k-induction through the subscriptions. When one
 * runs much longer than the query of its kind before, it asks the same query with the invariants of other versions: the
 * newest, if it arrived after the query started, then earlier ones (see {@link InvariantProbation}). If one answers
 * within the limit, the supplier interrupts k-induction, which takes the probe's answer (or asks again for a violation,
 * whose witness it needs from its own solver). When a version is on probation for the second time, the supplier also
 * rolls back to the earlier version that answered, and never publishes the conjuncts it dropped again.
 * <p>
 * <b>Nonlinear programs</b>: if a transition of the program has nonlinear arithmetic, only the conjuncts over a single
 * variable are published. On such programs bounds keep the queries of k-induction tractable, while a single relation
 * between two variables can make the solver hang, even one over variables that only occur linearly. The supplier itself
 * keeps every conjunct, so relations still help to prove candidates; each conjunct of an invariant is an invariant, so
 * any subset may be published.
 * <p>
 * <b>Abduction</b>: if enabled, the supplier does not only filter the interpolants, it also strengthens them: a
 * {@link CandidateStrengthener} proposes new candidates after each round of Houdini, by abduction from the rejected
 * ones (with their interpolant sequence as the first guess, see {@link InterpolantGuess}) and from the steps into the
 * error, and by splitting rejected equalities. Not on nonlinear programs, whose quantifiers can seldom be eliminated.
 * <p>
 * <b>Array elements</b>: if enabled, the supplier proposes invariants for loops that write an array element by element,
 * read off the transition system ({@link ArrayElementCandidates}), as soon as k-induction has built it.
 * <p>
 * <b>Scripts</b>: the supplier owns its script and is the only one to build terms in it. It copies the producers' terms
 * into it on its own thread; subscribers copy from it on theirs.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class InvariantSupplier<L extends IIcfgTransition<?>, A extends IAutomaton<L, IPredicate>>
		implements Runnable {

	/** How many rejected candidates are kept to be tried again; beyond that the oldest are forgotten. */
	private static final int MAX_RETRY_POOL = 1000;
	/** How often the supplier looks at the queries of k-induction when no message arrives, in ms. */
	private static final long WATCH_INTERVAL_MILLIS = 1000;
	/** How many earlier versions a probation tries, newest first. */
	private static final int PROBED_VERSIONS = 3;
	/**
	 * How many messages {@link #processPending()} processes at a time. The first round of a batch checks all of their
	 * candidates in one Houdini run, which publishes nothing before it ends; small batches publish their first
	 * invariants early.
	 */
	private static final int PENDING_BATCH_SIZE = 8;

	/**
	 * The settings of the probation.
	 *
	 * @param factor
	 *            a query is on probation once it runs this many times longer than the previous one of its kind
	 * @param minimumMillis
	 *            ... and at least this long
	 * @param solverTimeoutMillis
	 *            the per-query timeout of the supplier's solver, restored after a probe
	 */
	public record Probation(int factor, long minimumMillis, long solverTimeoutMillis) {
	}

	/**
	 * The settings of the abductive strengthening of candidates, see {@link CandidateStrengthener}.
	 *
	 * @param maxDepth
	 *            how many abductions away from a conjunct of an interpolant a candidate may be; the bound that makes the
	 *            strengthening end
	 * @param timeLimitMillis
	 *            how long one abduction may take; quantifier elimination does not always end in reasonable time
	 */
	public record Abduction(int maxDepth, long timeLimitMillis) {
	}

	/**
	 * The settings of the candidates for array elements that a loop writes, see {@link ArrayElementCandidates}.
	 *
	 * @param timeLimitMillis
	 *            how long computing them may take
	 */
	public record ArrayElements(long timeLimitMillis) {
	}

	private record Candidate(IcfgLocation location, Term term) {
	}

	/**
	 * The transition system k-induction built, with the script its formulas belong to.
	 */
	record BuiltSystem(PcTransitionSystem<CallNode<IPredicate>> system, ManagedScript script) {
	}

	private final ILogger mLogger;
	private final IUltimateServiceProvider mServices;
	private final ManagedScript mScript;
	// Set once, on the main thread, before the supplier runs.
	private INestedWordAutomaton<L, IPredicate> mAbstraction;
	// Whether a transition of the abstraction writes an array; set with mAbstraction.
	private boolean mWritesArray;
	// Whether a transition of the abstraction has nonlinear arithmetic; set with mAbstraction.
	private boolean mNonlinear;
	private final BlockingQueue<WorkerThreadResult<L, A>> mResultQueue;

	private final BlockingQueue<InvariantMessage> mInbox = new LinkedBlockingQueue<>();
	// Completed by k-induction through a subscription, see getChecker.
	private final CompletableFuture<BuiltSystem> mBuiltSystem = new CompletableFuture<>();
	private volatile boolean mStopped;
	// True once the CEGAR loop is done, before it shuts the supplier down and destroys its solver.
	private final BooleanSupplier mShuttingDown;
	// Guards mSubscriptions and mPublished, the only state shared with other threads besides the inbox.
	private final List<InvariantSubscription> mSubscriptions = new ArrayList<>();
	private final Map<IcfgLocation, Term> mPublished = new HashMap<>();
	private int mPublishedVersion;
	// What every subscription got last from offerWitnessCandidates
	private Map<IcfgLocation, Set<Term>> mWitnessCandidates = Map.of();

	// Everything below is only touched by the supplier thread.
	private final Map<ManagedScript, TermTransferrer> mTransferrers = new IdentityHashMap<>();
	private final Map<IcfgLocation, Set<Term>> mTrusted = new HashMap<>();
	private final Map<IcfgLocation, Set<Term>> mProven = new HashMap<>();
	private final Map<IcfgLocation, Set<Term>> mTried = new HashMap<>();
	private final Set<Candidate> mRetryPool = new LinkedHashSet<>();
	private boolean mKnownGrew;
	private InductivenessChecker mChecker;
	// null unless probation is enabled
	private final InvariantProbation mProbation;
	// null unless abduction is enabled
	private final Abduction mAbduction;
	// null unless candidates for array elements are enabled
	private final ArrayElements mArrayElements;
	// Computed with mChecker, checked in the next call of process, then null
	private Map<IcfgLocation, Set<Term>> mArrayElementCandidates;
	// Created with mChecker if abduction is enabled and the program is linear, null otherwise.
	private CandidateStrengthener mStrengthener;
	// When the queries of k-induction were watched last, see mustYield
	private long mLastWatchNanos = System.nanoTime();
	// The statistics of the abduction last logged, to log only what changed
	private String mLoggedAbductionStatistics;
	private int mNextGuessId;
	// Version i: the conjuncts published per location after the i-th publication; version 0 is empty.
	private final List<Map<IcfgLocation, Set<Term>>> mVersions = new ArrayList<>(List.of(Map.of()));
	// Conjuncts that a rollback dropped, never published again at their location.
	private final Map<IcfgLocation, Set<Term>> mRolledBack = new HashMap<>();
	// Version -> how many of its queries were on probation.
	private final Map<Integer, Integer> mStalls = new HashMap<>();

	/**
	 * Must be called on the main thread. The channels exist from here on, the abstraction follows with
	 * {@link #setAbstraction}: transferring it adds edges to the ICFG, which other workers must have read before.
	 *
	 * @param csToolkit
	 *            the supplier's own toolkit, whose script nobody else builds terms in
	 * @param resultQueue
	 *            where a crash is reported
	 * @param shuttingDown
	 *            whether the CEGAR loop is done, which is why a query may fail
	 * @param probation
	 *            the settings of the probation, or {@code null} to disable it
	 * @param abduction
	 *            the settings of the abductive strengthening of candidates, or {@code null} to disable it
	 * @param arrayElements
	 *            the settings of the candidates for array elements, or {@code null} to disable them
	 */
	public InvariantSupplier(final ILogger logger, final IUltimateServiceProvider services,
			final CfgSmtToolkit csToolkit, final BlockingQueue<WorkerThreadResult<L, A>> resultQueue,
			final BooleanSupplier shuttingDown, final Probation probation, final Abduction abduction,
			final ArrayElements arrayElements) {
		mLogger = logger;
		mServices = services;
		mScript = csToolkit.getManagedScript();
		mResultQueue = resultQueue;
		mShuttingDown = shuttingDown;
		mProbation = probation == null ? null
				: new InvariantProbation(mScript, probation.factor(), probation.minimumMillis(),
						probation.solverTimeoutMillis());
		mAbduction = abduction;
		mArrayElements = arrayElements;
	}

	/**
	 * Must be called on the main thread, before the supplier runs.
	 *
	 * @param abstraction
	 *            the initial abstraction, transferred to the supplier's script
	 */
	public void setAbstraction(final INestedWordAutomaton<L, IPredicate> abstraction) {
		if (mAbstraction != null) {
			throw new IllegalStateException("the invariant supplier already has an abstraction");
		}
		mAbstraction = abstraction;
		final TermClassifier classifier = new TermClassifier();
		final VpAlphabet<L> alphabet = abstraction.getVpAlphabet();
		for (final Set<L> letters : List.of(alphabet.getInternalAlphabet(), alphabet.getCallAlphabet(),
				alphabet.getReturnAlphabet())) {
			for (final L letter : letters) {
				final Term formula = letter.getTransformula().getFormula();
				classifier.checkTerm(formula);
				mWritesArray |= mArrayElements != null && ArrayElementCandidates.writesArray(formula);
			}
		}
		mNonlinear = classifier.hasNonlinearArithmetic();
		if (mNonlinear) {
			mLogger.info("InvariantSupplier: the program has nonlinear arithmetic, only single-variable conjuncts "
					+ "are published");
		}
	}

	/**
	 * @return the program location of an abstraction state
	 */
	public static IcfgLocation locationOf(final IPredicate state) {
		if (!(state instanceof ISLPredicate)) {
			throw new UnsupportedOperationException("abstraction state " + state + " is a "
					+ state.getClass().getSimpleName() + ", not an ISLPredicate, so it has no single program location");
		}
		return ((ISLPredicate) state).getProgramPoint();
	}

	/**
	 * @return the incoming channel, for producers
	 */
	public IInvariantSink sink() {
		return message -> {
			if (!mStopped) {
				mInbox.add(message);
			}
		};
	}

	/**
	 * @param target
	 *            the consumer's script
	 * @return a new outgoing channel, which starts with everything published so far
	 */
	public InvariantSubscription subscribe(final ManagedScript target) {
		final InvariantSubscription subscription =
				new InvariantSubscription(mScript, target, mProbation != null, mBuiltSystem);
		synchronized (mSubscriptions) {
			if (!mPublished.isEmpty()) {
				subscription.offer(mPublishedVersion, Map.copyOf(mPublished));
			}
			subscription.offerWitnessCandidates(mWitnessCandidates);
			mSubscriptions.add(subscription);
		}
		return subscription;
	}

	/**
	 * Stops the supplier from the outside: the sink drops every message from now on, and the inbox is emptied, so that
	 * it holds no terms of the producers any more. The thread of {@link #run()} stops at its next check; the caller
	 * also retires its timer and interrupts it.
	 */
	public void stop() {
		mStopped = true;
		mInbox.clear();
	}

	@Override
	public void run() {
		Thread.currentThread().setName("Invariant Supplier Thread");
		try {
			if (mAbstraction == null) {
				throw new IllegalStateException("the invariant supplier was started without an abstraction");
			}
			while (true) {
				final List<InvariantMessage> batch = new ArrayList<>();
				if (mStrengthener != null && mStrengthener.hasWork()) {
					// Abduction is queued: it goes on at once, after what waits in the inbox.
					final InvariantMessage first = mInbox.poll();
					if (first != null) {
						batch.add(first);
					}
				} else if (mProbation == null && !awaitsSystem()) {
					batch.add(mInbox.take());
				} else {
					// Wakes up now and then without a message, to watch the queries of k-induction, or to start the
					// work that needs no interpolant as soon as k-induction has built its transition system.
					final InvariantMessage first = mInbox.poll(WATCH_INTERVAL_MILLIS, TimeUnit.MILLISECONDS);
					if (first != null) {
						batch.add(first);
					}
				}
				mInbox.drainTo(batch);
				if (!mServices.getProgressMonitorService().continueProcessing()) {
					mLogger.info("InvariantSupplier: stopping, the time is up or it is no longer needed");
					return;
				}
				// If k-induction could not build its system, there is nothing to work on.
				final boolean seed = awaitsSystem() && mBuiltSystem.isDone()
						&& !mBuiltSystem.isCompletedExceptionally();
				if (seed) {
					// Creates the strengthener, which queues the abductions for the steps into the error, and the
					// candidates for array elements.
					getChecker();
				}
				if (!batch.isEmpty() || seed || mStrengthener != null && mStrengthener.hasWork()) {
					process(batch);
				}
				if (mProbation != null) {
					watch();
				}
			}
		} catch (final InterruptedException e) {
			Thread.currentThread().interrupt();
		} catch (final ToolchainCanceledException e) {
			mLogger.info("InvariantSupplier: stopping, " + e.getMessage());
		} catch (final Throwable t) {
			if (mShuttingDown.getAsBoolean()) {
				// The CEGAR loop is done and destroyed the solver under a query that was still running. The interrupt
				// flag is no evidence, it does not survive every library on the way. Nobody waits for a result.
				mLogger.info("InvariantSupplier: stopping, shut down during a query (" + t + ")");
				return;
			}
			mLogger.error("InvariantSupplier crashed: " + t);
			for (final StackTraceElement element : t.getStackTrace()) {
				mLogger.error("\tat " + element);
			}
			try {
				mResultQueue.put(WorkerThreadResult.crashed(WorkerType.INVARIANT, t, mScript, null));
			} catch (final InterruptedException e) {
				Thread.currentThread().interrupt();
			}
		} finally {
			mStopped = true;
			mInbox.clear();
		}
	}

	/**
	 * Processes the messages in the inbox and returns once it is empty, instead of waiting for more as {@link #run()}
	 * does: for a CEGAR loop that runs the supplier after TA has produced all of its interpolants and before
	 * k-induction starts, see {@code NwaCegarLoopWithKInduction}. The messages are processed in batches of
	 * {@link #PENDING_BATCH_SIZE}, and every round of a batch that proves something publishes it at once, so when the
	 * timer of the supplier's services runs out or its solver is destroyed, what was proven before stays published.
	 * Afterwards the supplier is stopped. Without probation only, which watches k-induction while it runs.
	 */
	public void processPending() {
		if (mAbstraction == null) {
			throw new IllegalStateException("the invariant supplier was started without an abstraction");
		}
		if (mProbation != null) {
			throw new IllegalStateException("the probation needs k-induction to run alongside the invariant supplier");
		}
		try {
			while (!mInbox.isEmpty()) {
				if (mStopped || !mServices.getProgressMonitorService().continueProcessing()) {
					mLogger.info("InvariantSupplier: stopping, the time is up, %d message(s) left unprocessed",
							mInbox.size());
					return;
				}
				final List<InvariantMessage> batch = new ArrayList<>();
				mInbox.drainTo(batch, PENDING_BATCH_SIZE);
				process(batch);
			}
			while (mStrengthener != null && mStrengthener.hasWork()) {
				if (mStopped || !mServices.getProgressMonitorService().continueProcessing()) {
					mLogger.info("InvariantSupplier: stopping, the time is up, abduction left unfinished");
					return;
				}
				process(List.of());
			}
			mLogger.info("InvariantSupplier: processed every message");
		} catch (final ToolchainCanceledException e) {
			mLogger.info("InvariantSupplier: stopping, " + e.getMessage());
		} catch (final RuntimeException e) {
			if (mShuttingDown.getAsBoolean()) {
				// The CEGAR loop destroyed the solver under a query that did not end in time.
				mLogger.info("InvariantSupplier: stopping, shut down during a query (" + e + ")");
				return;
			}
			throw e;
		} finally {
			mStopped = true;
			mInbox.clear();
		}
	}

	/**
	 * @return true if abduction or the candidates for array elements are enabled but cannot start yet: they do not need
	 *         an interpolant, only the transition system of k-induction
	 */
	private boolean awaitsSystem() {
		return (mAbduction != null || proposesArrayElements()) && !mNonlinear && mChecker == null;
	}

	/** @return true if {@link ArrayElementCandidates} may have something to propose for this program */
	private boolean proposesArrayElements() {
		return mArrayElements != null && mWritesArray && !mNonlinear;
	}

	private void process(final List<InvariantMessage> batch) {
		// Trusted invariants first and published at once: they need no transition system, which may take long to
		// build the first time an interpolant arrives.
		final Set<IcfgLocation> changed = new LinkedHashSet<>();
		for (final InvariantMessage message : batch) {
			if (message instanceof final TrustedInvariants trusted) {
				takeTrusted(trusted, changed);
			}
		}
		publish(changed);
		changed.clear();

		final Map<IcfgLocation, Set<Term>> candidates = new LinkedHashMap<>();
		int sequences = 0;
		for (final InvariantMessage message : batch) {
			if (message instanceof final InterpolantSequence sequence) {
				takeCandidates(sequence, candidates);
				sequences++;
			}
		}
		if (mChecker == null) {
			// No interpolant arrived yet, so there is nothing to check and nothing was rejected.
			return;
		}
		final int[] checkedAndProven = new int[2];
		if (mArrayElementCandidates != null) {
			// On their own: if the solver cannot decide one of them, the interpolants are still checked.
			final Map<IcfgLocation, Set<Term>> arrayElements = mArrayElementCandidates;
			mArrayElementCandidates = null;
			final Map<IcfgLocation, Set<Term>> proposed = new LinkedHashMap<>();
			addAll(proposed, arrayElements);
			houdini(arrayElements, changed, checkedAndProven);
			if (checkedAndProven[1] == 0) {
				// Refuted together, or undecided. In the retry pool they could keep the solver from deciding the others.
				mRetryPool.removeIf(candidate -> proposed.getOrDefault(candidate.location(), Set.of())
						.contains(candidate.term()));
			}
			mLogger.info("InvariantSupplier: array elements, %d candidate check(s), %d proven", checkedAndProven[0],
					checkedAndProven[1]);
		}
		final int provenArrayElements = checkedAndProven[1];
		// Houdini first: the interpolants, and what they make inductive in the retry pool.
		houdini(candidates, changed, checkedAndProven);
		final int provenInterpolants = checkedAndProven[1] - provenArrayElements;
		// Then abduction, while nothing else waits; what it does not get to stays queued for the next call.
		final boolean abduced = mStrengthener != null && mStrengthener.hasWork() && !mustYield();
		if (abduced) {
			do {
				houdini(mStrengthener.next(known(), this::mustYield), changed, checkedAndProven);
			} while (mStrengthener.hasWork() && !mustYield());
		}
		if (sequences > 0 || checkedAndProven[0] > 0) {
			mLogger.info(
					"InvariantSupplier: %d interpolant sequence(s), %d candidate check(s), %d proven (%d for array "
							+ "elements, %d from interpolants, %d by abduction), %d waiting for a retry",
					sequences, checkedAndProven[0], checkedAndProven[1], provenArrayElements, provenInterpolants,
					checkedAndProven[1] - provenArrayElements - provenInterpolants, mRetryPool.size());
		}
		if (abduced && !mStrengthener.hasWork()) {
			final String statistics = mStrengthener.getStatistics();
			if (!statistics.equals(mLoggedAbductionStatistics)) {
				mLoggedAbductionStatistics = statistics;
				mLogger.info("InvariantSupplier: abduction done for now, so far %s", statistics);
			}
		}
		publish(changed);
		offerWitnessCandidates();
	}

	/**
	 * Checks {@code candidates} with Houdini, and again with the retry pool whenever something new was proven, until
	 * nothing new is proven. Publishes what is proven at once, since the next round may not end before the solver is
	 * destroyed, see {@link #processPending}, and hands what is rejected to the strengthener.
	 *
	 * @param checkedAndProven
	 *            gets the number of candidate checks and of proven candidates added
	 */
	private void houdini(final Map<IcfgLocation, Set<Term>> candidates, final Set<IcfgLocation> changed,
			final int[] checkedAndProven) {
		Map<IcfgLocation, Set<Term>> round = candidates;
		while (true) {
			if (mKnownGrew) {
				mKnownGrew = false;
				takeRetryPool(round);
			}
			final int size = count(round);
			if (size == 0) {
				return;
			}
			checkedAndProven[0] += size;
			final Map<IcfgLocation, Set<Term>> rejected = new LinkedHashMap<>();
			final int newlyProven = checkAndRemember(round, changed, rejected);
			checkedAndProven[1] += newlyProven;
			if (newlyProven > 0) {
				publish(changed);
				changed.clear();
				offerWitnessCandidates();
			}
			if (mStrengthener != null) {
				mStrengthener.rejected(rejected);
			}
			if (newlyProven == 0) {
				return;
			}
			round = new LinkedHashMap<>();
		}
	}

	/**
	 * @return true if abduction must give way: a message waits, or the queries of k-induction are due to be watched.
	 *         A point at which to switch tasks, not a limit: the abduction goes on in the next call of process.
	 */
	private boolean mustYield() {
		return !mInbox.isEmpty()
				|| mProbation != null && System.nanoTime() - mLastWatchNanos >= WATCH_INTERVAL_MILLIS * 1_000_000;
	}

	/**
	 * Gives every subscription all candidates for the invariants of a correctness witness: everything known, also what
	 * {@link #publish} withholds or a rollback dropped (both for the speed of k-induction, not because it might not
	 * hold), and the candidates waiting for a retry. k-induction checks them before it uses any.
	 */
	private void offerWitnessCandidates() {
		final Map<IcfgLocation, Set<Term>> candidates = new HashMap<>(known());
		for (final Candidate candidate : mRetryPool) {
			candidates.computeIfAbsent(candidate.location(), x -> new LinkedHashSet<>()).add(candidate.term());
		}
		final Map<IcfgLocation, Set<Term>> frozen = new HashMap<>();
		candidates.forEach((location, terms) -> frozen.put(location, Collections.unmodifiableSet(terms)));
		synchronized (mSubscriptions) {
			mWitnessCandidates = Collections.unmodifiableMap(frozen);
			for (final InvariantSubscription subscription : mSubscriptions) {
				subscription.offerWitnessCandidates(mWitnessCandidates);
			}
		}
	}

	private void takeTrusted(final TrustedInvariants message, final Set<IcfgLocation> changed) {
		for (final Map.Entry<IcfgLocation, Term> entry : message.invariants().entrySet()) {
			for (final Term conjunct : SmtUtils.getConjuncts(transfer(message.source(), entry.getValue()))) {
				if (SmtUtils.isTrueLiteral(conjunct)) {
					continue;
				}
				if (mTrusted.computeIfAbsent(entry.getKey(), x -> new LinkedHashSet<>()).add(conjunct)) {
					changed.add(entry.getKey());
					mKnownGrew = true;
				}
			}
		}
		mLogger.info("InvariantSupplier: took invariants of %d location(s) from %s", message.invariants().size(),
				message.origin());
	}

	private void takeCandidates(final InterpolantSequence message, final Map<IcfgLocation, Set<Term>> candidates) {
		final InductivenessChecker checker = getChecker();
		// The sequence as a guess: at a location the trace visits more than once, what holds at each visit.
		final Map<IcfgLocation, Term> guess = new LinkedHashMap<>();
		for (int i = 0; i < message.locations().size(); i++) {
			final IcfgLocation location = message.locations().get(i);
			if (!checker.hasNode(location)) {
				continue;
			}
			final Term interpolant = transfer(message.source(), message.interpolants().get(i));
			guess.merge(location, interpolant, (a, b) -> SmtUtils.or(mScript.getScript(), a, b));
			final Set<Term> tried = mTried.computeIfAbsent(location, x -> new LinkedHashSet<>());
			for (final Term conjunct : SmtUtils.getConjuncts(interpolant)) {
				if (SmtUtils.isTrueLiteral(conjunct) || isKnown(location, conjunct) || !tried.add(conjunct)) {
					continue;
				}
				if (checker.isExpressible(conjunct)) {
					candidates.computeIfAbsent(location, x -> new LinkedHashSet<>()).add(conjunct);
				}
			}
		}
		if (mStrengthener != null && !guess.isEmpty()) {
			mStrengthener.addGuess(new InterpolantGuess(mNextGuessId++, guess));
		}
	}

	private void takeRetryPool(final Map<IcfgLocation, Set<Term>> round) {
		for (final Candidate candidate : mRetryPool) {
			if (isKnown(candidate.location(), candidate.term())) {
				continue;
			}
			round.computeIfAbsent(candidate.location(), x -> new LinkedHashSet<>()).add(candidate.term());
		}
		mRetryPool.clear();
	}

	/**
	 * Checks {@code candidates}, adds what is inductive to the proven invariants and the rest to the retry pool.
	 *
	 * @param rejected
	 *            gets the candidates that are not inductive; not those the solver could not decide
	 * @return how many were proven
	 */
	private int checkAndRemember(final Map<IcfgLocation, Set<Term>> candidates, final Set<IcfgLocation> changed,
			final Map<IcfgLocation, Set<Term>> rejected) {
		final Map<IcfgLocation, Set<Term>> inductive = mChecker.check(known(), candidates);
		if (inductive == null) {
			mLogger.warn("InvariantSupplier: the solver could not decide whether %d candidate(s) are inductive, "
					+ "they wait for a retry", count(candidates));
		}
		int proven = 0;
		for (final Map.Entry<IcfgLocation, Set<Term>> entry : candidates.entrySet()) {
			final Set<Term> good = inductive == null ? Collections.emptySet()
					: inductive.getOrDefault(entry.getKey(), Collections.emptySet());
			for (final Term candidate : entry.getValue()) {
				if (good.contains(candidate)) {
					mProven.computeIfAbsent(entry.getKey(), x -> new LinkedHashSet<>()).add(candidate);
					changed.add(entry.getKey());
					proven++;
				} else {
					addToRetryPool(new Candidate(entry.getKey(), candidate));
					if (inductive != null) {
						rejected.computeIfAbsent(entry.getKey(), x -> new LinkedHashSet<>()).add(candidate);
					}
				}
			}
		}
		if (proven > 0) {
			mKnownGrew = true;
		}
		return proven;
	}

	private void addToRetryPool(final Candidate candidate) {
		mRetryPool.add(candidate);
		final Iterator<Candidate> oldest = mRetryPool.iterator();
		while (mRetryPool.size() > MAX_RETRY_POOL) {
			oldest.next();
			oldest.remove();
		}
	}

	private void publish(final Set<IcfgLocation> changed) {
		if (changed.isEmpty()) {
			return;
		}
		final Map<IcfgLocation, Set<Term>> version = new HashMap<>(mVersions.get(mVersions.size() - 1));
		final Map<IcfgLocation, Term> update = new HashMap<>();
		int withheld = 0;
		for (final IcfgLocation location : changed) {
			final Set<Term> published = new LinkedHashSet<>();
			final Set<Term> rolledBack = mRolledBack.getOrDefault(location, Collections.emptySet());
			for (final Term conjunct : knownAt(location)) {
				if (mNonlinear && conjunct.getFreeVars().length > 1) {
					withheld++;
				} else if (!rolledBack.contains(conjunct)) {
					published.add(conjunct);
				}
			}
			if (published.equals(version.getOrDefault(location, Collections.emptySet()))) {
				continue;
			}
			if (published.isEmpty()) {
				version.remove(location);
			} else {
				version.put(location, published);
			}
			// An empty invariant is published as true, to replace one that was rolled back.
			update.put(location, SmtUtils.and(mScript.getScript(), published));
		}
		if (withheld > 0) {
			mLogger.info("InvariantSupplier: withheld %d conjunct(s) relating several variables", withheld);
		}
		if (update.isEmpty()) {
			return;
		}
		mVersions.add(version);
		final int number = mVersions.size() - 1;
		synchronized (mSubscriptions) {
			mPublished.putAll(update);
			mPublishedVersion = number;
			for (final InvariantSubscription subscription : mSubscriptions) {
				subscription.offer(number, Map.copyOf(update));
			}
		}
		mLogger.info("InvariantSupplier: published version %d, invariants of %d location(s)", number, update.size());
	}

	// ------------------------------------------------------------------------------------------------------------
	// Probation
	// ------------------------------------------------------------------------------------------------------------

	private void watch() {
		mLastWatchNanos = System.nanoTime();
		final List<InvariantSubscription> subscriptions;
		synchronized (mSubscriptions) {
			subscriptions = new ArrayList<>(mSubscriptions);
		}
		for (final InvariantSubscription subscription : subscriptions) {
			final RunningQuery query = mProbation.due(subscription);
			if (query != null) {
				probe(subscription, query);
			}
		}
	}

	/**
	 * Asks the slow query with other invariants: first the newest version, if the query runs with an older one (e.g.
	 * new interpolants arrived meanwhile), then earlier versions, newest first. The first one that answers within the
	 * limit gives k-induction its answer, and k-induction is interrupted. The published invariants are rolled back only
	 * if the version of the query was already on probation before, and never to an empty version: a single fast probe
	 * says little about the next queries.
	 */
	private void probe(final InvariantSubscription subscription, final RunningQuery query) {
		final long limit = mProbation.limitMillis(subscription, query.kind());
		final Map<IcfgLocation, Set<Term>> current = mVersions.get(query.version());
		final int stalls = mStalls.merge(query.version(), 1, Integer::sum);
		mLogger.info("InvariantSupplier: probation, the %s case at k=%d with version %d runs longer than %d ms",
				query.kind(), query.k(), query.version(), limit);
		final List<Integer> candidates = new ArrayList<>();
		final int newest = mVersions.size() - 1;
		if (newest > query.version()) {
			candidates.add(newest);
		}
		for (int earlier = query.version() - 1; earlier >= Math.max(0, query.version() - PROBED_VERSIONS); earlier--) {
			candidates.add(earlier);
		}
		for (final int version : candidates) {
			final Map<IcfgLocation, Set<Term>> candidate = mVersions.get(version);
			if (candidate.equals(current) || containsRolledBack(candidate)) {
				continue;
			}
			final long start = System.nanoTime();
			final LBool answer = mProbation.ask(getChecker(), query.kind(), query.k(), candidate, limit);
			mLogger.info("InvariantSupplier: probation, version %d answers %s in %d ms", version, answer,
					(System.nanoTime() - start) / 1_000_000);
			if (answer == LBool.UNKNOWN) {
				continue;
			}
			if (!query.equals(subscription.runningQuery())) {
				mLogger.info("InvariantSupplier: probation, k-induction answered meanwhile");
				return;
			}
			if (version < query.version() && stalls > 1 && !candidate.isEmpty()) {
				rollBack(current, candidate, version);
			}
			if (subscription.interrupt(query.kind(), query.k(), answer)) {
				mLogger.info("InvariantSupplier: probation, interrupted k-induction and handed it the answer");
			} else {
				mLogger.info("InvariantSupplier: probation, k-induction answered before the interrupt");
			}
			return;
		}
		mLogger.info("InvariantSupplier: probation, no other version answers within %d ms, k-induction goes on", limit);
	}

	private boolean containsRolledBack(final Map<IcfgLocation, Set<Term>> version) {
		for (final Map.Entry<IcfgLocation, Set<Term>> entry : version.entrySet()) {
			final Set<Term> rolledBack = mRolledBack.getOrDefault(entry.getKey(), Collections.emptySet());
			if (!Collections.disjoint(rolledBack, entry.getValue())) {
				return true;
			}
		}
		return false;
	}

	/**
	 * Drops what {@code current} has beyond {@code target}, for good, and publishes the result.
	 */
	private void rollBack(final Map<IcfgLocation, Set<Term>> current, final Map<IcfgLocation, Set<Term>> target,
			final int targetVersion) {
		final Set<IcfgLocation> changed = new LinkedHashSet<>(current.keySet());
		changed.addAll(target.keySet());
		int dropped = 0;
		for (final Map.Entry<IcfgLocation, Set<Term>> entry : current.entrySet()) {
			final Set<Term> beyond = new LinkedHashSet<>(entry.getValue());
			beyond.removeAll(target.getOrDefault(entry.getKey(), Collections.emptySet()));
			dropped += beyond.size();
			mRolledBack.computeIfAbsent(entry.getKey(), x -> new LinkedHashSet<>()).addAll(beyond);
		}
		mLogger.warn("InvariantSupplier: probation, rolling back to version %d, dropping %d conjunct(s)", targetVersion,
				dropped);
		publish(changed);
	}

	/**
	 * The checker on the transition system of k-induction. The supplier does not build the system itself: it is the
	 * same encoding of the same initial abstraction, and building it can take minutes and gigabytes on a big program.
	 * So the first call waits until k-induction has built it, and copies it into the supplier's script. The states are
	 * the same objects in both, since every transfer of the abstraction keeps its states.
	 */
	private InductivenessChecker getChecker() {
		if (mChecker == null) {
			final BuiltSystem built = awaitBuiltSystem();
			final TransferrerWithVariableCache transferrer =
					new TransferrerWithVariableCache(built.script().getScript(), mScript);
			final PcTransitionSystem<CallNode<IPredicate>> system = built.system().transfer(
					transferrer::transferTransFormula, built.system().getCounterSort().in(mScript.getScript()));
			mChecker = new InductivenessChecker(mLogger, mScript, system);
			if (mAbduction != null && !mNonlinear) {
				final TransitionAbducer abducer =
						new TransitionAbducer(mServices, mScript, system.stepComposer(mServices, mLogger, mScript),
								mAbduction.timeLimitMillis());
				mStrengthener = new CandidateStrengthener(mLogger, mScript.getScript(), mChecker, abducer,
						mAbduction.maxDepth());
				mLogger.info("InvariantSupplier: abductive strengthening of candidates is on");
			}
			if (proposesArrayElements()) {
				mArrayElementCandidates = arrayElementCandidates(system);
			}
			mLogger.info(
					"InvariantSupplier: transition system of k-induction with %d pc value(s), %d loop head(s), "
							+ "%d waypoint(s)",
					system.getNumNodes(), system.getHeadNodes().size(), system.getWaypointNodes().size());
		}
		return mChecker;
	}

	/** @return null if there is no candidate */
	private Map<IcfgLocation, Set<Term>> arrayElementCandidates(final PcTransitionSystem<CallNode<IPredicate>> system) {
		final long start = System.nanoTime();
		final IProgressMonitorService monitor = mServices.getProgressMonitorService();
		final IUltimateServiceProvider limited = monitor.registerChildTimer(mServices,
				monitor.getChildTimer(mArrayElements.timeLimitMillis()));
		final Map<IcfgLocation, Set<Term>> result = new LinkedHashMap<>();
		try {
			ArrayElementCandidates
					.compute(limited, mLogger, mScript, system.getVars(), system.stepComposer(limited, mLogger, mScript))
					.forEach((pc, terms) -> result
							.computeIfAbsent(mChecker.locationOf(pc), x -> new LinkedHashSet<>()).addAll(terms));
		} catch (final ToolchainCanceledException e) {
			if (!monitor.continueProcessing()) {
				// Not the time limit of this call, but of the whole analysis.
				throw e;
			}
			mLogger.info("InvariantSupplier: array elements, no candidates within %d ms",
					mArrayElements.timeLimitMillis());
			return null;
		}
		mLogger.info("InvariantSupplier: array elements, %d candidate(s) in %d ms", count(result),
				(System.nanoTime() - start) / 1_000_000);
		return result.isEmpty() ? null : result;
	}

	/**
	 * @return the transition system once k-induction has built it; throws what building it threw, or a
	 *         {@link ToolchainCanceledException} if the supplier is stopped first
	 */
	private BuiltSystem awaitBuiltSystem() {
		while (true) {
			try {
				return mBuiltSystem.get(WATCH_INTERVAL_MILLIS, TimeUnit.MILLISECONDS);
			} catch (final TimeoutException e) {
				if (mStopped || mShuttingDown.getAsBoolean()
						|| !mServices.getProgressMonitorService().continueProcessing()) {
					throw new ToolchainCanceledException(InvariantSupplier.class,
							"waiting for the transition system of k-induction");
				}
			} catch (final InterruptedException e) {
				Thread.currentThread().interrupt();
				throw new ToolchainCanceledException(InvariantSupplier.class,
						"waiting for the transition system of k-induction");
			} catch (final ExecutionException e) {
				// Building it again would fail the same way.
				final Throwable cause = e.getCause();
				if (cause instanceof final RuntimeException runtime) {
					throw runtime;
				}
				if (cause instanceof final Error error) {
					throw error;
				}
				throw new IllegalStateException("k-induction could not build its transition system", cause);
			}
		}
	}

	private Term transfer(final ManagedScript source, final Term term) {
		if (source == mScript) {
			return term;
		}
		return mTransferrers.computeIfAbsent(source, s -> new TermTransferrer(s.getScript(), mScript.getScript()))
				.transform(term);
	}

	private boolean isKnown(final IcfgLocation location, final Term conjunct) {
		return mTrusted.getOrDefault(location, Collections.emptySet()).contains(conjunct)
				|| mProven.getOrDefault(location, Collections.emptySet()).contains(conjunct);
	}

	private Set<Term> knownAt(final IcfgLocation location) {
		final Set<Term> result = new LinkedHashSet<>(mTrusted.getOrDefault(location, Collections.emptySet()));
		result.addAll(mProven.getOrDefault(location, Collections.emptySet()));
		return result;
	}

	private Map<IcfgLocation, Set<Term>> known() {
		final Map<IcfgLocation, Set<Term>> result = new HashMap<>();
		for (final IcfgLocation location : mTrusted.keySet()) {
			result.put(location, knownAt(location));
		}
		for (final IcfgLocation location : mProven.keySet()) {
			result.put(location, knownAt(location));
		}
		return result;
	}

	private static void addAll(final Map<IcfgLocation, Set<Term>> target, final Map<IcfgLocation, Set<Term>> source) {
		source.forEach((location, terms) -> target.computeIfAbsent(location, x -> new LinkedHashSet<>()).addAll(terms));
	}

	private static int count(final Map<IcfgLocation, Set<Term>> candidates) {
		return candidates.values().stream().mapToInt(Set::size).sum();
	}
}
