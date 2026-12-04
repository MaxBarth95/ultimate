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

import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Assert first what a relational argument needs, and last what only counting needs: the initialization procedure,
 * the statements that fix a variable to a literal value (e.g. {@code a := 10}, {@code i := 0}), and the pure guards
 * at locations that occur more than once in the trace (loop heads and recursion entries, including the loop exit
 * guard).
 *
 * A counting reason for infeasibility (the loop or recursion cannot be left after this number of unrollings) needs
 * the concrete start values or the guards of every unrolling. A relational reason (e.g. {@code sum(n, m)} keeps
 * {@code n + m}, so the result is {@code a + b}) needs neither. If the first partition is already unsatisfiable,
 * the counting reason never enters the interpolants.
 *
 * Found from an LLM answer on {@code recursive-simple/sum_10x0-1}. On the first repeated trace of
 * {@code sum_10x0-1}, {@code sum_15x0-1} and {@code sum_25x0-1} this order gives a perfect interpolant sequence and
 * none of the other orders does; leaving out only the literal assignments is not enough, because the solver then
 * counts with the recursion guards ({@code n > 0, n - 1 > 0, n - 2 <= 0}).
 */
public class AssertOrderRelationalCore<L extends IAction> implements IAssertOrder<L> {
	private static final String INIT_PROCEDURE = "ULTIMATE.init";

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		final Map<Object, Integer> sourceCount = new HashMap<>();
		for (int i = 0; i < trace.length(); i++) {
			final Object source = getSource(trace.getSymbol(i));
			if (source != null) {
				sourceCount.merge(source, 1, Integer::sum);
			}
		}
		final Set<Integer> first = new HashSet<>();
		for (int i = 0; i < trace.length(); i++) {
			final L action = trace.getSymbol(i);
			if (INIT_PROCEDURE.equals(action.getPrecedingProcedure())
					|| INIT_PROCEDURE.equals(action.getSucceedingProcedure())) {
				continue;
			}
			final UnmodifiableTransFormula tf = action.getTransformula();
			final Set<TermVariable> assigned = assignedOutVars(tf);
			if (fixesLiteral(tf, assigned)) {
				continue;
			}
			final Object source = getSource(action);
			final boolean internal = !trace.isCallPosition(i) && !trace.isReturnPosition(i);
			if (internal && assigned.isEmpty() && source != null && sourceCount.get(source) > 1) {
				continue;
			}
			first.add(i);
		}
		if (first.isEmpty()) {
			return List.of(AssertOrderUtils.getTraceDifference(trace, first));
		}
		return List.of(first, AssertOrderUtils.getTraceDifference(trace, first));
	}

	private static Object getSource(final Object letter) {
		if (letter instanceof final IIcfgTransition<?> transition) {
			return transition.getSource();
		}
		return null;
	}

	/**
	 * Output variables that differ from the input variable of the same program variable, i.e. the variables the
	 * statement assigns or havocs.
	 */
	private static Set<TermVariable> assignedOutVars(final UnmodifiableTransFormula tf) {
		final Set<TermVariable> outVars = new HashSet<>();
		tf.getOutVars().forEach((pv, tv) -> {
			if (tf.getInVars().get(pv) != tv) {
				outVars.add(tv);
			}
		});
		return outVars;
	}

	/**
	 * Whether some conjunct of the formula is an equality between an assigned variable and a literal.
	 */
	private static boolean fixesLiteral(final UnmodifiableTransFormula tf, final Set<TermVariable> assigned) {
		for (final Term conjunct : SmtUtils.getConjuncts(tf.getFormula())) {
			if (!(conjunct instanceof final ApplicationTerm app) || !"=".equals(app.getFunction().getName())
					|| app.getParameters().length != 2) {
				continue;
			}
			final Term lhs = app.getParameters()[0];
			final Term rhs = app.getParameters()[1];
			if (isAssignedAndLiteral(lhs, rhs, assigned) || isAssignedAndLiteral(rhs, lhs, assigned)) {
				return true;
			}
		}
		return false;
	}

	private static boolean isAssignedAndLiteral(final Term var, final Term literal, final Set<TermVariable> assigned) {
		return var instanceof TermVariable && assigned.contains(var) && SmtUtils.tryToConvertToLiteral(literal) != null;
	}
}
