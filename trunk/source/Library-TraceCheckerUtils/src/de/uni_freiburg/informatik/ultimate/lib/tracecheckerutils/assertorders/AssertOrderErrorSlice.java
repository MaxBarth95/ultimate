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
import java.util.Collections;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderStatements.Statement;

/**
 * Assert the data-dependence slice of the error condition first. The error condition is the guard of the last
 * position that has one (see {@link AssertOrderStatements}). Going backward from it, a statement joins the slice if it
 * defines a relevant variable, and then the variables it reads become relevant.
 * <ol>
 * <li>Thin slice: the positions with a sliced assignment, plus the positions with a guard all of whose variables are
 * relevant (e.g. a guard on an error variable itself).</li>
 * <li>Wide slice (control dependence): additionally the positions with a guard that mentions a relevant variable or
 * that lies in a position with a sliced assignment (in the large-block encoding, its branch or loop guard); the
 * variables of these guards become relevant as well.</li>
 * <li>The rest: statements about variables the error does not depend on, e.g. an independent loop counter with its
 * exit guard.</li>
 * </ol>
 *
 * A reason can only refute the error if it constrains the variables of the error condition. A counter that only
 * controls how often a loop runs never flows into them; its counting reason (initialization, increments, exit guard)
 * is not in the thin slice, while the relational reason consists of exactly the statements that compute the error
 * variables. If the thin slice is unsatisfiable on its own, the solver never sees the counter. Ported from the Python
 * prototype {@code error_slice_oracle.py} (LETTER mode) of the order-sensitivity experiment (2026-12-04); designed for
 * {@code RunningExample/tworeasons.c}, where the thin slice gives the verified perfect LLM answer. Unlike the
 * prototype, which reads the statement text, the variables come from the transition formulas: local variables of
 * different procedures are different, every memory array is a variable of its own, and assignments to dead variables
 * (which the transition formula omits) define nothing, so the slices can be smaller.
 */
public class AssertOrderErrorSlice<L extends IAction> implements IAssertOrder<L> {

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		final List<List<Statement>> statements = new ArrayList<>(trace.length());
		for (int i = 0; i < trace.length(); i++) {
			statements.add(AssertOrderStatements.getStatements(trace, i));
		}
		final int err = AssertOrderStatements.getErrorPosition(trace);
		final Set<Integer> thin = slice(trace, statements, err, false);
		final Set<Integer> wide = slice(trace, statements, err, true);
		wide.removeAll(thin);
		return AssertOrderUtils.completeBatches(trace.length(), List.of(new TreeSet<>(thin), new TreeSet<>(wide)));
	}

	/**
	 * The positions of the (thin or wide) slice of the error condition at position err.
	 */
	private static <L extends IAction> Set<Integer> slice(final NestedWord<L> trace,
			final List<List<Statement>> statements, final int err, final boolean wide) {
		final Set<Integer> result = new HashSet<>();
		final Set<Object> relevant = new HashSet<>();
		// seed: the guards of the error position (internal positions only)
		final Set<Statement> seeds = Collections.newSetFromMap(new IdentityHashMap<>());
		if (!trace.isCallPosition(err) && !trace.isReturnPosition(err)) {
			for (final Statement s : statements.get(err)) {
				if (!s.isAssignment()) {
					seeds.add(s);
					relevant.addAll(s.uses());
				}
			}
		}
		if (!seeds.isEmpty()) {
			result.add(err);
		}
		for (int i = err; i >= 0; i--) {
			final List<Statement> assignments = new ArrayList<>();
			final List<Statement> guards = new ArrayList<>();
			for (final Statement s : statements.get(i)) {
				if (seeds.contains(s)) {
					continue;
				}
				(s.isAssignment() ? assignments : guards).add(s);
			}
			final Set<Statement> marked = Collections.newSetFromMap(new IdentityHashMap<>());
			// Guards are treated as if they preceded the assignments of the position (as the branch and loop guards of
			// a large block do): they see the variables made relevant by the assignments.
			for (int sweep = 0; sweep < (wide ? 2 : 1); sweep++) {
				final boolean controlled = wide && assignments.stream().anyMatch(marked::contains);
				boolean changed = true;
				while (changed) {
					changed = false;
					for (final Statement s : assignments) {
						if (!marked.contains(s) && !Collections.disjoint(s.defs(), relevant)) {
							marked.add(s);
							relevant.addAll(s.uses());
							changed = true;
						}
					}
				}
				for (final Statement s : guards) {
					if (marked.contains(s) || s.uses().isEmpty()) {
						continue;
					}
					if (relevant.containsAll(s.uses())) {
						marked.add(s);
					} else if (wide && (controlled || !Collections.disjoint(s.uses(), relevant))) {
						marked.add(s);
						relevant.addAll(s.uses());
					}
				}
			}
			if (!marked.isEmpty()) {
				result.add(i);
			}
		}
		return result;
	}
}
