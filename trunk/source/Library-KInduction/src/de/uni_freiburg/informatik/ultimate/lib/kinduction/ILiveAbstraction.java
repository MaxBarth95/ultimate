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

import java.util.Set;

/**
 * Where k-induction learns, while it runs, which parts of its transition system can still be on a feasible error
 * path, so that it can drop the rest, see {@link TransitionSystemShrinker}. Trace abstraction is such a source: every
 * feasible error path stays in its refined abstraction, so a path between two states that the refined abstraction does
 * not have is on no feasible error path.
 * <p>
 * Called by the k-induction thread, possibly while another thread publishes a new abstraction: an implementation has
 * to be thread-safe.
 *
 * @param <STATE>
 *            the states of k-induction's automaton
 * @author Max Barth (max.barth@lmu.de)
 */
public interface ILiveAbstraction<STATE> {

	/**
	 * What one refined abstraction says about the paths between the states of k-induction's automaton.
	 *
	 * @param <STATE>
	 *            the states of k-induction's automaton
	 */
	interface LiveAbstraction<STATE> {
		/** Increases with every new abstraction, so that k-induction only looks at one once. */
		int version();

		/**
		 * The nodes that a path of one or more transitions of the refined abstraction reaches from {@code source}
		 * without passing through another node on the way. May return more, but must return every node that a
		 * feasible error path goes to from {@code source} with no node in between. Calls and returns may count as
		 * plain transitions.
		 *
		 * @param source
		 *            a state of k-induction's automaton, an element of {@code nodes}
		 * @param nodes
		 *            the states of k-induction's automaton that end the paths looked for; the same set in every call
		 *            of one k-induction, which must not change
		 * @return the nodes reached, a subset of {@code nodes}
		 */
		Set<STATE> reachedNodes(STATE source, Set<STATE> nodes);
	}

	/**
	 * Never waits.
	 *
	 * @return the latest abstraction, or {@code null} if there is none yet
	 */
	LiveAbstraction<STATE> latest();
}
