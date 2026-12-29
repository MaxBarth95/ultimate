/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the
 * ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE TraceCheckerUtils Library,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the licensors of the
 * ULTIMATE TraceCheckerUtils Library grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;

/**
 * Assert the updates and the error check first, the loop guards later, and the loop exit guards last. Loops are found
 * from repeated source locations ({@link AssertOrderLoops}), guards from the transition formulas
 * ({@link AssertOrderStatements}).
 * <ol>
 * <li>The positions without a guard (assignments, calls, returns), the error position (the last position with a
 * guard) and everything after it, and the positions with a guard outside every loop run (preconditions, branches
 * before or after the loops).</li>
 * <li>The positions with a guard inside a loop run (loop entry guards and branch conditions of the unrolled
 * iterations, exits of inner loops).</li>
 * <li>The positions with a guard at an exit edge (the last visit of each loop head).</li>
 * </ol>
 *
 * A counting reason always needs a guard that compares the counter with its bound, normally the loop exit
 * {@code assume !(i < N)}. A relational reason such as {@code x == y} against {@code x != y} needs only the
 * assignments, the initialization and the error check. Asserting these first exposes every guard-free reason before
 * any counting reason, also when the counter is one of the error variables. Unlike the depth-based orders it separates
 * the exit guard from the initialization and the error check, which all have depth 0. In the large-block encoding a
 * loop guard shares its letter with the loop body, so in practice this is often "exit guards last". Ported from the
 * Python prototype {@code guards_last_oracle.py} (LETTER mode) of the order-sensitivity experiment (2026-12-04),
 * designed for {@code RunningExample/tworeasons.c}.
 */
public class AssertOrderGuardsLast<L extends IAction> implements IAssertOrder<L> {

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		final AssertOrderLoops loops = AssertOrderLoops.of(trace);
		final int err = AssertOrderStatements.getErrorPosition(trace);
		final List<List<Integer>> batches = List.of(new ArrayList<>(), new ArrayList<>(), new ArrayList<>());
		for (int i = 0; i < trace.length(); i++) {
			final int cls;
			if (i >= err || !AssertOrderStatements.hasGuard(trace, i)) {
				cls = 0;
			} else if (loops.getExits().contains(i)) {
				cls = 2;
			} else if (loops.isInside(i)) {
				cls = 1;
			} else {
				cls = 0;
			}
			batches.get(cls).add(i);
		}
		return AssertOrderUtils.completeBatches(trace.length(), batches);
	}
}
