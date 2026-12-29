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
import java.util.function.IntFunction;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.ConjunctId;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Conjunct-level variant of {@link AssertOrderConstantsLast} (order
 * {@code AssertCodeBlockOrderType.CONSTANTS_LAST_CONJUNCTS}): the first batch consists of every conjunct of the SSA
 * that is not an equality between a variable and an integer literal (e.g. {@code (= x 5)}, {@code (= 5 x)},
 * {@code (= x (- 5))}), at all positions outside the initialization procedure; everything else (the literal
 * equalities and the initialization) is asserted as the last batch. If the first batch would be empty, all conjuncts
 * form one batch.
 *
 * This is the deterministic counterpart of the Python oracle {@code constants_last_oracle.py} in CONJUNCT mode: it
 * produces the conjunct batches that an oracle answer for {@code LLM_CONJUNCT_ORDER} would produce, and they are
 * asserted on the same path (conjunct-level for trace checks that assert conjuncts, projected to positions for Craig
 * interpolation). Conjuncts are numbered as {@link SmtUtils#getConjuncts(Term)} numbers them; a call position is one
 * element (number 0), as in the conjunct-level assertion.
 *
 * Unlike {@link AssertOrderConstantsLast}, which works on whole positions, a position such as
 * {@code assume a < 6; b := 0} is split: the guard {@code a < 6} stays in the first batch, only {@code b = 0} goes
 * last.
 */
public final class AssertOrderConstantsLastConjuncts {
	private static final String INIT_PROCEDURE = "ULTIMATE.init";
	private static final String INT_SORT = "Int";

	private AssertOrderConstantsLastConjuncts() {
		// utility class
	}

	/**
	 * The raw conjunct batches (before repair and completion) for the given trace.
	 *
	 * @param ssaFormulaAtNonCallPos
	 *            the SSA formula of each non-call position
	 * @return one batch (the conjuncts to assert first); the caller completes the rest as the last batch
	 */
	public static <L extends IAction> List<List<ConjunctId>> conjunctBatches(final NestedWord<L> trace,
			final IntFunction<Term> ssaFormulaAtNonCallPos) {
		final List<Term[]> conjuncts = new ArrayList<>(trace.length());
		final boolean[] inInit = new boolean[trace.length()];
		for (int i = 0; i < trace.length(); i++) {
			final L action = trace.getSymbol(i);
			inInit[i] = INIT_PROCEDURE.equals(action.getPrecedingProcedure())
					|| INIT_PROCEDURE.equals(action.getSucceedingProcedure());
			conjuncts.add(trace.isCallPosition(i) ? null : SmtUtils.getConjuncts(ssaFormulaAtNonCallPos.apply(i)));
		}
		return conjunctBatches(conjuncts, inInit);
	}

	/**
	 * @param conjuncts
	 *            for every position its conjuncts, or null for a call position (one element)
	 * @param inInit
	 *            for every position whether it belongs to the initialization procedure
	 */
	public static List<List<ConjunctId>> conjunctBatches(final List<Term[]> conjuncts, final boolean[] inInit) {
		final List<ConjunctId> first = new ArrayList<>();
		final List<ConjunctId> all = new ArrayList<>();
		for (int pos = 0; pos < conjuncts.size(); pos++) {
			final Term[] cs = conjuncts.get(pos);
			final int n = cs == null ? 1 : cs.length;
			for (int k = 0; k < n; k++) {
				final ConjunctId id = new ConjunctId(pos, k);
				all.add(id);
				if (!inInit[pos] && (cs == null || !isLiteralEquality(cs[k]))) {
					first.add(id);
				}
			}
		}
		return List.of(first.isEmpty() ? all : first);
	}

	/**
	 * Whether the term is an equality between a variable (an SSA constant or a term variable) and an integer
	 * literal, in either order; the literal may be negative ({@code (- 5)}).
	 */
	public static boolean isLiteralEquality(final Term term) {
		if (!(term instanceof final ApplicationTerm appTerm) || !"=".equals(appTerm.getFunction().getName())
				|| appTerm.getParameters().length != 2) {
			return false;
		}
		final Term lhs = appTerm.getParameters()[0];
		final Term rhs = appTerm.getParameters()[1];
		return isVariable(lhs) && isIntLiteral(rhs) || isIntLiteral(lhs) && isVariable(rhs);
	}

	private static boolean isVariable(final Term term) {
		if (term instanceof TermVariable) {
			return true;
		}
		return term instanceof final ApplicationTerm appTerm && appTerm.getParameters().length == 0
				&& !appTerm.getFunction().isIntern();
	}

	private static boolean isIntLiteral(final Term term) {
		if (!INT_SORT.equals(term.getSort().getName())) {
			return false;
		}
		if (term instanceof ConstantTerm) {
			return true;
		}
		return term instanceof final ApplicationTerm appTerm && "-".equals(appTerm.getFunction().getName())
				&& appTerm.getParameters().length == 1 && appTerm.getParameters()[0] instanceof ConstantTerm;
	}
}
