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

import java.util.HashSet;
import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Assert first every position that does not fix a variable to a literal value and is not part of the initialization
 * procedure; assert the positions that do (e.g. {@code a := 10}, {@code i := 0}) and the initialization procedure
 * last. A position fixes a variable to a literal if some conjunct of its formula is an equality between an assigned
 * variable and a literal. Unlike {@link AssertOrderRelationalCore}, the guards stay in the first batch.
 *
 * A counting reason for infeasibility (the loop or recursion cannot be left after this number of unrollings) needs
 * the concrete start values. A relational reason (e.g. {@code sum(n, m)} keeps {@code n + m}, so the result is
 * {@code a + b}), or a bound argument that relates a counter to its guard, does not. If the first batch is already
 * unsatisfiable, the counting reason never enters the interpolants. Found from an LLM answer on
 * {@code recursive-simple/sum_10x0-1}. On the first repeated trace of {@code loop-simple/nested_5} and
 * {@code nested_6} (five nested counter loops) this order gives a perfect interpolant sequence.
 */
public class AssertOrderConstantsLast<L extends IAction> implements IAssertOrder<L> {
	private static final String INIT_PROCEDURE = "ULTIMATE.init";

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		final Set<Integer> first = new HashSet<>();
		for (int i = 0; i < trace.length(); i++) {
			final L action = trace.getSymbol(i);
			if (!INIT_PROCEDURE.equals(action.getPrecedingProcedure())
					&& !INIT_PROCEDURE.equals(action.getSucceedingProcedure())
					&& !fixesLiteral(action.getTransformula())) {
				first.add(i);
			}
		}
		return AssertOrderUtils.completeBatches(trace.length(), List.of(first));
	}

	/**
	 * Whether some conjunct of the formula is an equality between an assigned variable (an output variable that
	 * differs from the input variable of the same program variable) and a literal. Auxiliary variables count as
	 * assigned: they hold the value of a variable that is assigned in the statement but dead afterwards (e.g.
	 * {@code retValue := 1; #res := retValue} becomes {@code aux = 1 && #res = aux}).
	 */
	private static boolean fixesLiteral(final UnmodifiableTransFormula tf) {
		final Set<TermVariable> outVars = new HashSet<>();
		tf.getOutVars().forEach((pv, tv) -> {
			if (tf.getInVars().get(pv) != tv) {
				outVars.add(tv);
			}
		});
		outVars.addAll(tf.getAuxVars());
		for (final Term conjunct : SmtUtils.getConjuncts(tf.getFormula())) {
			if (!(conjunct instanceof ApplicationTerm) || !"=".equals(((ApplicationTerm) conjunct).getFunction().getName())
					|| ((ApplicationTerm) conjunct).getParameters().length != 2) {
				continue;
			}
			final Term lhs = ((ApplicationTerm) conjunct).getParameters()[0];
			final Term rhs = ((ApplicationTerm) conjunct).getParameters()[1];
			if (isOutVarAndLiteral(lhs, rhs, outVars) || isOutVarAndLiteral(rhs, lhs, outVars)) {
				return true;
			}
		}
		return false;
	}

	private static boolean isOutVarAndLiteral(final Term var, final Term literal, final Set<TermVariable> outVars) {
		return var instanceof TermVariable && outVars.contains(var) && SmtUtils.tryToConvertToLiteral(literal) != null;
	}
}
