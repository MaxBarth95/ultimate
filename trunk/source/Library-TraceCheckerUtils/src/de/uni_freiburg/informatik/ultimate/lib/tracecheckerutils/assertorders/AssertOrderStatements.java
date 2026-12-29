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
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * The statements of a trace position, read from its {@link UnmodifiableTransFormula}: which conjuncts assign a
 * variable and which are guards (non-trivial assumes), and which variables each of them defines and reads. Shared by
 * {@link AssertOrderErrorSlice} and {@link AssertOrderGuardsLast}.
 *
 * <ul>
 * <li>A variable is <i>assigned</i> by a position if its output variable differs from its input variable (assignment
 * or havoc).</li>
 * <li>A conjunct of the formula is an <i>assignment</i> if it is an equality one of whose sides mentions an assigned
 * output variable or is an auxiliary variable. If one side is such a variable on its own, that is the defined
 * variable, otherwise every assigned output variable in the equality is. Every other conjunct (except {@code true}) is
 * a <i>guard</i>.</li>
 * <li>An assigned variable that no assignment conjunct defines is havocked: it gets a definition without uses.</li>
 * <li>Auxiliary variables are treated as variables local to their position (they tie the conjuncts of one position
 * together).</li>
 * <li>Call and return positions consist of assignments only (the parameters of the callee from the arguments, the
 * left-hand side from the return values).</li>
 * </ul>
 */
public final class AssertOrderStatements {

	/**
	 * A statement (conjunct) of a position. Variables are {@link IProgramVar}s or, for auxiliary variables, a
	 * {@link AuxVar} local to the position.
	 */
	public record Statement(boolean isAssignment, Set<Object> defs, Set<Object> uses) {
	}

	/**
	 * An auxiliary variable of the formula at a position (auxiliary variables of different positions are different,
	 * even if the same letter occurs several times).
	 */
	public record AuxVar(int position, TermVariable tv) {
	}

	private AssertOrderStatements() {
		// utility class
	}

	/**
	 * The statements of the given position.
	 */
	public static <L extends IAction> List<Statement> getStatements(final NestedWord<L> trace, final int pos) {
		final UnmodifiableTransFormula tf = trace.getSymbol(pos).getTransformula();
		final Map<TermVariable, IProgramVar> tv2pv = new HashMap<>();
		tf.getInVars().forEach((pv, tv) -> tv2pv.put(tv, pv));
		final Set<TermVariable> assignedOut = new HashSet<>();
		tf.getOutVars().forEach((pv, tv) -> {
			tv2pv.put(tv, pv);
			if (tf.getInVars().get(pv) != tv) {
				assignedOut.add(tv);
			}
		});
		final Set<TermVariable> aux = tf.getAuxVars();
		final List<Statement> result = new ArrayList<>();
		final Set<IProgramVar> defined = new HashSet<>();
		for (final Term conjunct : SmtUtils.getConjuncts(tf.getFormula())) {
			if (SmtUtils.isTrueLiteral(conjunct)) {
				continue;
			}
			final Set<TermVariable> defTvs = definedBy(conjunct, assignedOut, aux);
			final Set<Object> defs = new HashSet<>();
			final Set<Object> uses = new HashSet<>();
			for (final TermVariable tv : conjunct.getFreeVars()) {
				final Object var = aux.contains(tv) ? new AuxVar(pos, tv) : tv2pv.get(tv);
				if (var == null) {
					continue;
				}
				if (defTvs.contains(tv)) {
					defs.add(var);
					if (var instanceof final IProgramVar pv) {
						defined.add(pv);
					}
				} else {
					uses.add(var);
				}
			}
			result.add(new Statement(!defTvs.isEmpty(), defs, uses));
		}
		for (final TermVariable tv : assignedOut) {
			final IProgramVar pv = tv2pv.get(tv);
			if (!defined.contains(pv)) {
				result.add(new Statement(true, Set.of(pv), Set.of()));
			}
		}
		return result;
	}

	/**
	 * The variables an assignment conjunct defines; empty iff the conjunct is a guard.
	 */
	private static Set<TermVariable> definedBy(final Term conjunct, final Set<TermVariable> assignedOut,
			final Set<TermVariable> aux) {
		if (!(conjunct instanceof final ApplicationTerm app) || !"=".equals(app.getFunction().getName())
				|| app.getParameters().length != 2) {
			return Set.of();
		}
		for (final Term side : app.getParameters()) {
			if (side instanceof final TermVariable tv && (assignedOut.contains(tv) || aux.contains(tv))) {
				return Set.of(tv);
			}
		}
		final Set<TermVariable> result = new HashSet<>();
		for (final TermVariable tv : conjunct.getFreeVars()) {
			if (assignedOut.contains(tv)) {
				result.add(tv);
			}
		}
		return result;
	}

	/**
	 * @return true iff the position is an internal position whose formula has a guard (a non-trivial assume)
	 */
	public static <L extends IAction> boolean hasGuard(final NestedWord<L> trace, final int pos) {
		if (trace.isCallPosition(pos) || trace.isReturnPosition(pos)) {
			return false;
		}
		return getStatements(trace, pos).stream().anyMatch(s -> !s.isAssignment());
	}

	/**
	 * The position of the error condition: the last position with a guard (the last position if there is none).
	 */
	public static <L extends IAction> int getErrorPosition(final NestedWord<L> trace) {
		for (int i = trace.length() - 1; i >= 0; i--) {
			if (hasGuard(trace, i)) {
				return i;
			}
		}
		return trace.length() - 1;
	}
}
