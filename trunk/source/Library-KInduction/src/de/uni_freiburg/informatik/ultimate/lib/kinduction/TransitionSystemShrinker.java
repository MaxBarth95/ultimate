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

import java.util.BitSet;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.ILiveAbstraction.LiveAbstraction;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.CallNode;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;

/**
 * Shrinks the transition system of k-induction while it runs, to the part that can still be on a feasible error path,
 * as {@link ILiveAbstraction} says.
 * <p>
 * An edge of the transition system with a formula stands for paths of letters of the automaton from its source state
 * to its target state whose inner states are no ends of edges (a chain or union of transitions that
 * {@code ProcedureSummaries} composed, a summarized call, a single transition, ...). It is left out if no path of the
 * refined abstraction leads from its source state to its target state without passing through another end of an edge.
 * Every feasible error path is a path of the refined abstraction, so for every step of it on the edge, the refined
 * abstraction has such a path: the restricted system has every feasible error path of the program.
 * <p>
 * This is a check per edge: an edge stays as a whole if one of its paths does, and two edges that each have a path
 * stay even if the refined abstraction has no path that takes both.
 * <p>
 * The pc values and cut graphs stay as they are, see {@link PcTransitionSystem#restrictTo}: every step of the restricted
 * system is a step of the system before, so what k-induction proved about the old system so far ("no error within k
 * steps") holds for the new one, and it goes on at the same k. Rebuilding the transition system for the refined
 * abstraction instead could merge loop heads and change what a step is, so those results would not carry over, and it
 * would redo the loop analysis.
 * <p>
 * The refined abstractions only ever cut edges: an edge left out stays left out, even if a later abstraction has a path
 * for it again. That is sound since every abstraction has every feasible error path.
 *
 * @param <STATE>
 *            state type
 * @author Max Barth (max.barth@lmu.de)
 */
public final class TransitionSystemShrinker<STATE> {

	private final PcTransitionSystem<CallNode<STATE>> mSystem;
	private final ILiveAbstraction<STATE> mLiveAbstraction;
	private final ILogger mLogger;
	/** The states at an end of an edge with a formula, which end the paths an edge stands for. */
	private final Set<STATE> mNodes;
	/** The version of the last abstraction looked at, -1 for none. */
	private int mVersion = -1;
	private final BitSet mDisabled = new BitSet();

	public TransitionSystemShrinker(final PcTransitionSystem<CallNode<STATE>> system,
			final ILiveAbstraction<STATE> liveAbstraction, final ILogger logger) {
		mSystem = system;
		mLiveAbstraction = liveAbstraction;
		mLogger = logger;
		final Set<STATE> nodes = new LinkedHashSet<>();
		for (int edge = 0; edge < mSystem.getNumEdges(); edge++) {
			nodes.add(mSystem.getEdgeSource(edge).getState());
			nodes.add(mSystem.getEdgeTarget(edge).getState());
		}
		mNodes = Collections.unmodifiableSet(nodes);
	}

	/**
	 * Looks at the latest refined abstraction, if there is a new one, and restricts the transition system to the edges
	 * it leaves.
	 *
	 * @return whether the transition system lost edges
	 */
	public boolean update() {
		final LiveAbstraction<STATE> latest = mLiveAbstraction.latest();
		if (latest == null || latest.version() == mVersion) {
			return false;
		}
		if (latest.version() < mVersion) {
			throw new IllegalStateException(
					"The version of the live abstraction went back from " + mVersion + " to " + latest.version());
		}
		mVersion = latest.version();
		final long start = System.nanoTime();
		final Map<STATE, Set<STATE>> reached = new HashMap<>();
		final BitSet disabled = (BitSet) mDisabled.clone();
		for (int edge = 0; edge < mSystem.getNumEdges(); edge++) {
			if (disabled.get(edge)) {
				continue;
			}
			final STATE source = mSystem.getEdgeSource(edge).getState();
			final STATE target = mSystem.getEdgeTarget(edge).getState();
			if (!reached.computeIfAbsent(source, s -> latest.reachedNodes(s, mNodes)).contains(target)) {
				disabled.set(edge);
			}
		}
		final int newlyDisabled = disabled.cardinality() - mDisabled.cardinality();
		mLogger.info(
				"KInduction: the abstraction (version %d) leaves %d of %d edge(s) of the transition system, %d fewer "
						+ "than before, %d source(s) searched, %d ms",
				mVersion, mSystem.getNumEdges() - disabled.cardinality(), mSystem.getNumEdges(), newlyDisabled,
				reached.size(), (System.nanoTime() - start) / 1_000_000);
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
}
