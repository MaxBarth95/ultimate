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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.kinduction;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicReference;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.ILiveAbstraction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.ISLPredicate;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.AbstractCegarLoop.AutomatonType;

/**
 * Tells the k-induction workers the refined abstraction of the parallel CEGAR loop, so that they can shrink their
 * transition systems, see {@code TransitionSystemShrinker}.
 * <p>
 * A refinement with an interpolant automaton only removes infeasible traces, and the dead-end removal after it only
 * removes states from which no error is reachable. So every feasible error path of the program stays a path of the
 * abstraction. A refinement with an error automaton removes a trace that is feasible (or, for an unknown trace check,
 * may be), so once there has been one, nothing is published any more: what k-induction got before still has every
 * feasible error path.
 * <p>
 * The states of a worker's automaton are those of the main thread's abstraction it was transferred from, and the states
 * of every refined abstraction are made from them, so a state of each is at a program location. A worker asks, for one
 * of its states, which of its nodes the refined abstraction reaches from the states at the same location, through
 * locations without nodes only, see {@link ILiveAbstraction.LiveAbstraction#reachedNodes}. Calls and returns count as
 * plain transitions, which only reaches more.
 * <p>
 * The main thread publishes after each refinement a snapshot of the abstraction's transitions, never the abstraction
 * itself, which a later dead-end removal may change. The locations of its states are looked up by the k-induction
 * thread that asks first, so a state without a single location (e.g. of a concurrent program) retires that worker and
 * not the CEGAR loop.
 *
 * @param <L>
 *            letter type
 * @author Max Barth (max.barth@lmu.de)
 */
public final class LiveAbstractionPublisher<L> {

	private final ILogger mLogger;
	private final List<Subscription> mSubscriptions = new ArrayList<>();
	/** Whether a refinement removed a trace that may be feasible, after which nothing is published any more. */
	private boolean mStopped;
	private int mVersion;

	public LiveAbstractionPublisher(final ILogger logger) {
		mLogger = logger;
	}

	/** The transitions of one refined abstraction, immutable. */
	private static final class Snapshot {
		private final int mVersion;
		private final IPredicate[] mStates;
		/** The successors of each state by its index, over transitions of every kind. */
		private final int[][] mSuccessors;

		private Snapshot(final int version, final IPredicate[] states, final int[][] successors) {
			mVersion = version;
			mStates = states;
			mSuccessors = successors;
		}
	}

	/** What one k-induction worker reads. */
	private static final class Subscription implements ILiveAbstraction<IPredicate> {
		private final Set<IPredicate> mWorkerStates;
		private final AtomicReference<View> mLatest = new AtomicReference<>();
		/** Looked up by the first caller, see {@link #workerStatesAt()}. */
		private Map<IcfgLocation, List<IPredicate>> mWorkerStatesAt;
		/** The set of nodes {@link #mNodeLocations} and {@link #mBlocking} are for. */
		private Set<IPredicate> mNodes;
		/** The locations of a node. */
		private Set<IcfgLocation> mNodeLocations;
		/** The locations where every state of the worker is a node, which a path does not pass. */
		private Set<IcfgLocation> mBlocking;

		private Subscription(final Set<IPredicate> workerStates) {
			mWorkerStates = workerStates;
		}

		@Override
		public LiveAbstraction<IPredicate> latest() {
			return mLatest.get();
		}

		private synchronized Map<IcfgLocation, List<IPredicate>> workerStatesAt() {
			if (mWorkerStatesAt == null) {
				final Map<IcfgLocation, List<IPredicate>> result = new HashMap<>();
				for (final IPredicate state : mWorkerStates) {
					result.computeIfAbsent(location(state), l -> new ArrayList<>()).add(state);
				}
				mWorkerStatesAt = result;
			}
			return mWorkerStatesAt;
		}

		/** Computes {@link #mNodeLocations} and {@link #mBlocking} for {@code nodes}, if they are not for it yet. */
		private synchronized void nodesAre(final Set<IPredicate> nodes) {
			if (nodes == mNodes) {
				return;
			}
			final Set<IcfgLocation> nodeLocations = new HashSet<>();
			final Set<IcfgLocation> blocking = new HashSet<>();
			for (final Map.Entry<IcfgLocation, List<IPredicate>> entry : workerStatesAt().entrySet()) {
				if (entry.getValue().stream().anyMatch(nodes::contains)) {
					nodeLocations.add(entry.getKey());
				}
				if (entry.getValue().stream().allMatch(nodes::contains)) {
					blocking.add(entry.getKey());
				}
			}
			for (final IPredicate node : nodes) {
				if (!mWorkerStates.contains(node)) {
					throw new IllegalArgumentException("The node " + node + " is no state of the k-induction worker");
				}
			}
			mNodeLocations = nodeLocations;
			mBlocking = blocking;
			mNodes = nodes;
		}
	}

	/** One snapshot as one worker sees it. */
	private static final class View implements ILiveAbstraction.LiveAbstraction<IPredicate> {
		private final Snapshot mSnapshot;
		private final Subscription mSubscription;
		/** The location of each state of the snapshot, and the states at each location, looked up by the first caller. */
		private IcfgLocation[] mLocationOf;
		private Map<IcfgLocation, List<Integer>> mStatesAt;

		private View(final Snapshot snapshot, final Subscription subscription) {
			mSnapshot = snapshot;
			mSubscription = subscription;
		}

		@Override
		public int version() {
			return mSnapshot.mVersion;
		}

		private synchronized void locate() {
			if (mLocationOf != null) {
				return;
			}
			final IcfgLocation[] locationOf = new IcfgLocation[mSnapshot.mStates.length];
			final Map<IcfgLocation, List<Integer>> statesAt = new HashMap<>();
			for (int i = 0; i < locationOf.length; i++) {
				locationOf[i] = location(mSnapshot.mStates[i]);
				statesAt.computeIfAbsent(locationOf[i], l -> new ArrayList<>()).add(i);
			}
			mStatesAt = statesAt;
			mLocationOf = locationOf;
		}

		@Override
		public Set<IPredicate> reachedNodes(final IPredicate source, final Set<IPredicate> nodes) {
			if (!nodes.contains(source)) {
				throw new IllegalArgumentException("The source " + source + " is no node");
			}
			mSubscription.nodesAre(nodes);
			locate();
			final Set<IcfgLocation> nodeLocations = mSubscription.mNodeLocations;
			final Set<IcfgLocation> blocking = mSubscription.mBlocking;
			final boolean[] visited = new boolean[mSnapshot.mStates.length];
			final Deque<Integer> worklist = new ArrayDeque<>();
			final Set<IcfgLocation> reached = new HashSet<>();
			// The states at the source's location are only left: they count as reached once a transition leads to them.
			worklist.addAll(mStatesAt.getOrDefault(location(source), Collections.emptyList()));
			while (!worklist.isEmpty()) {
				for (final int successor : mSnapshot.mSuccessors[worklist.poll()]) {
					if (visited[successor]) {
						continue;
					}
					visited[successor] = true;
					final IcfgLocation location = mLocationOf[successor];
					if (nodeLocations.contains(location)) {
						reached.add(location);
					}
					if (!blocking.contains(location)) {
						worklist.add(successor);
					}
				}
			}
			final Set<IPredicate> result = new LinkedHashSet<>();
			final Map<IcfgLocation, List<IPredicate>> workerStatesAt = mSubscription.workerStatesAt();
			for (final IcfgLocation location : reached) {
				for (final IPredicate state : workerStatesAt.get(location)) {
					if (nodes.contains(state)) {
						result.add(state);
					}
				}
			}
			return result;
		}
	}

	/**
	 * @return the one location of {@code state}
	 * @throws UnsupportedOperationException
	 *             if it has none or several
	 */
	private static IcfgLocation location(final IPredicate state) {
		if (!(state instanceof ISLPredicate)) {
			throw new UnsupportedOperationException("Shrinking the k-induction transition system needs states at one "
					+ "program location, but " + state + " is a " + state.getClass().getSimpleName());
		}
		final IcfgLocation location = ((ISLPredicate) state).getProgramPoint();
		if (location == null) {
			throw new UnsupportedOperationException(
					"Shrinking the k-induction transition system needs states at a program location, but " + state
							+ " has none");
		}
		return location;
	}

	/**
	 * Subscribes a k-induction worker.
	 *
	 * @param workerStates
	 *            the states of the worker's automaton, which must not change any more
	 * @return what the worker reads
	 */
	public ILiveAbstraction<IPredicate> subscribe(final Set<IPredicate> workerStates) {
		final Subscription subscription = new Subscription(Collections.unmodifiableSet(workerStates));
		mSubscriptions.add(subscription);
		return subscription;
	}

	/**
	 * Publishes the abstraction after a refinement.
	 *
	 * @param abstraction
	 *            the abstraction after the refinement and its dead-end removal
	 * @param automatonType
	 *            what the refinement subtracted
	 * @param refinement
	 *            the number of the refinement, for the log
	 */
	public void publish(final INestedWordAutomaton<L, IPredicate> abstraction, final AutomatonType automatonType,
			final int refinement) {
		if (mStopped) {
			return;
		}
		if (automatonType != AutomatonType.INTERPOLANT) {
			mStopped = true;
			mLogger.info("Main: refinement %d subtracted an %s automaton, which may remove a feasible error path, the "
					+ "k-induction transition system shrinks no more", refinement, automatonType);
			return;
		}
		final long start = System.nanoTime();
		final IPredicate[] states = abstraction.getStates().toArray(new IPredicate[0]);
		final Map<IPredicate, Integer> index = new HashMap<>();
		for (int i = 0; i < states.length; i++) {
			index.put(states[i], i);
		}
		final int[][] successors = new int[states.length][];
		long numTransitions = 0;
		for (int i = 0; i < states.length; i++) {
			final Set<Integer> succ = new LinkedHashSet<>();
			for (final OutgoingInternalTransition<L, IPredicate> t : abstraction.internalSuccessors(states[i])) {
				succ.add(indexOf(index, t.getSucc()));
			}
			for (final OutgoingCallTransition<L, IPredicate> t : abstraction.callSuccessors(states[i])) {
				succ.add(indexOf(index, t.getSucc()));
			}
			for (final OutgoingReturnTransition<L, IPredicate> t : abstraction.returnSuccessors(states[i])) {
				succ.add(indexOf(index, t.getSucc()));
			}
			successors[i] = succ.stream().mapToInt(Integer::intValue).toArray();
			numTransitions += successors[i].length;
		}
		mVersion++;
		final Snapshot snapshot = new Snapshot(mVersion, states, successors);
		for (final Subscription subscription : mSubscriptions) {
			subscription.mLatest.set(new View(snapshot, subscription));
		}
		mLogger.info("Main: published the abstraction after refinement %d (version %d) to the k-induction workers, %d "
				+ "state(s), %d successor pair(s), %d ms", refinement, mVersion, states.length, numTransitions,
				(System.nanoTime() - start) / 1_000_000);
	}

	private static int indexOf(final Map<IPredicate, Integer> index, final IPredicate state) {
		final Integer result = index.get(state);
		if (result == null) {
			throw new IllegalStateException("The successor " + state + " is no state of the abstraction");
		}
		return result;
	}
}
