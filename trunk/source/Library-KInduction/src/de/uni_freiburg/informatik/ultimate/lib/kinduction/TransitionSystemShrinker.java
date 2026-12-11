/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE KInduction Library.
 *
 * The ULTIMATE KInduction Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE KInduction Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE KInduction Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE KInduction Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE KInduction Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.kinduction;

import java.util.ArrayDeque;
import java.util.BitSet;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.ILiveLetters.LiveLetters;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.CallNode;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;

/**
 * Shrinks the transition system of k-induction while it runs, to the part that can still be on a feasible error path,
 * as {@link ILiveLetters} says.
 * <p>
 * An edge of the transition system with a formula stands for paths of letters of the abstraction from its source state
 * to its target state (a chain of transitions, a summarized call, a call into an unfolded callee, ...). It is left out
 * if no path of live transitions leads from its source state to its target state, where a transition is live if its
 * letter is; calls and returns count as plain edges here, so the search may find paths that the abstraction does not
 * have, which only keeps more edges. Every feasible error path uses live letters only, so every step of it is a step of
 * the restricted system: the restricted system has every feasible error path of the program.
 * <p>
 * The pc values and cut graphs stay as they are, see {@link PcTransitionSystem#restrictTo}: every step of the restricted
 * system is a step of the system before, so what k-induction proved about the old system so far ("no error within k
 * steps") holds for the new one, and it goes on at the same k. Rebuilding the transition system for the live letters
 * instead could merge loop heads and change what a step is, so those results would not carry over, and it would redo
 * the loop analysis.
 * <p>
 * The sets of live letters only ever cut edges: an edge left out stays left out, even if a later set has its letters
 * again. That is sound since every set has every letter of every feasible error path.
 *
 * @param <LETTER>
 *            letter type
 * @param <STATE>
 *            state type
 * @author Max Barth (max.barth@lmu.de)
 */
public final class TransitionSystemShrinker<LETTER, STATE> {

	private final INestedWordAutomaton<LETTER, STATE> mAbstraction;
	private final PcTransitionSystem<CallNode<STATE>> mSystem;
	private final ILiveLetters<LETTER> mLiveLetters;
	private final ILogger mLogger;
	/** The version of the last set of live letters looked at, -1 for none. */
	private int mVersion = -1;
	private final BitSet mDisabled = new BitSet();

	public TransitionSystemShrinker(final INestedWordAutomaton<LETTER, STATE> abstraction,
			final PcTransitionSystem<CallNode<STATE>> system, final ILiveLetters<LETTER> liveLetters,
			final ILogger logger) {
		mAbstraction = abstraction;
		mSystem = system;
		mLiveLetters = liveLetters;
		mLogger = logger;
	}

	/**
	 * Looks at the latest set of live letters, if there is a new one, and restricts the transition system to the edges
	 * it leaves.
	 *
	 * @return whether the transition system lost edges
	 */
	public boolean update() {
		final LiveLetters<LETTER> latest = mLiveLetters.latest();
		if (latest == null || latest.version() == mVersion) {
			return false;
		}
		if (latest.version() < mVersion) {
			throw new IllegalStateException(
					"The version of the live letters went back from " + mVersion + " to " + latest.version());
		}
		mVersion = latest.version();
		final long start = System.nanoTime();
		final Map<STATE, Set<STATE>> liveSuccessors = liveSuccessors(latest.letters());
		final Map<STATE, Set<STATE>> reachable = new HashMap<>();
		final BitSet disabled = (BitSet) mDisabled.clone();
		for (int edge = 0; edge < mSystem.getNumEdges(); edge++) {
			if (disabled.get(edge)) {
				continue;
			}
			final STATE source = mSystem.getEdgeSource(edge).getState();
			final STATE target = mSystem.getEdgeTarget(edge).getState();
			if (!reachable.computeIfAbsent(source, s -> reachableFrom(s, liveSuccessors)).contains(target)) {
				disabled.set(edge);
			}
		}
		final int newlyDisabled = disabled.cardinality() - mDisabled.cardinality();
		mLogger.info(
				"KInduction: %d live letter(s) (version %d) leave %d of %d edge(s) of the transition system, %d "
						+ "fewer than before, %d ms",
				latest.letters().size(), mVersion, mSystem.getNumEdges() - disabled.cardinality(),
				mSystem.getNumEdges(), newlyDisabled, (System.nanoTime() - start) / 1_000_000);
		if (newlyDisabled == 0) {
			return false;
		}
		mDisabled.or(disabled);
		mSystem.restrictTo(mDisabled);
		return true;
	}

	/** @return whether the transition system has lost any edge */
	public boolean hasShrunk() {
		return !mDisabled.isEmpty();
	}

	/** For each state, the states a live transition of any kind leads to. */
	private Map<STATE, Set<STATE>> liveSuccessors(final Set<LETTER> live) {
		final Map<STATE, Set<STATE>> result = new HashMap<>();
		for (final STATE state : mAbstraction.getStates()) {
			final Set<STATE> successors = new LinkedHashSet<>();
			for (final OutgoingInternalTransition<LETTER, STATE> t : mAbstraction.internalSuccessors(state)) {
				if (live.contains(t.getLetter())) {
					successors.add(t.getSucc());
				}
			}
			for (final OutgoingCallTransition<LETTER, STATE> t : mAbstraction.callSuccessors(state)) {
				if (live.contains(t.getLetter())) {
					successors.add(t.getSucc());
				}
			}
			for (final OutgoingReturnTransition<LETTER, STATE> t : mAbstraction.returnSuccessors(state)) {
				if (live.contains(t.getLetter())) {
					successors.add(t.getSucc());
				}
			}
			if (!successors.isEmpty()) {
				result.put(state, successors);
			}
		}
		return result;
	}

	/** @return the states that one or more live transitions lead to from {@code start} */
	private static <STATE> Set<STATE> reachableFrom(final STATE start, final Map<STATE, Set<STATE>> successors) {
		final Set<STATE> visited = new HashSet<>();
		final Deque<STATE> worklist = new ArrayDeque<>();
		for (final STATE successor : successors.getOrDefault(start, Collections.emptySet())) {
			if (visited.add(successor)) {
				worklist.add(successor);
			}
		}
		while (!worklist.isEmpty()) {
			for (final STATE successor : successors.getOrDefault(worklist.poll(), Collections.emptySet())) {
				if (visited.add(successor)) {
					worklist.add(successor);
				}
			}
		}
		return visited;
	}
}
