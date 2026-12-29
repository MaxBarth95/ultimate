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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants;

import java.util.List;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Weakens a candidate equality {@code a = b} over integers or reals into the two inequalities {@code a <= b} and
 * {@code a >= b}. Houdini can only keep or drop a candidate as a whole; split, it may keep the half that is inductive,
 * e.g. the bound {@code i <= n} of a loop whose interpolant said {@code i = n} at its exit.
 * <p>
 * An equality of bit-vectors is split both ways, unsigned and signed, since the signedness of the program's variables
 * is not known here; Houdini keeps whichever halves hold.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
final class EqualitySplitter {

	private EqualitySplitter() {
		// static methods only
	}

	/**
	 * @return the inequalities, or an empty list if {@code candidate} is no equality of two integer, real or bit-vector
	 *         terms
	 */
	static List<Term> split(final Script script, final Term candidate) {
		if (!(candidate instanceof final ApplicationTerm application)
				|| !"=".equals(application.getFunction().getName()) || application.getParameters().length != 2) {
			return List.of();
		}
		final Term lhs = application.getParameters()[0];
		final Term rhs = application.getParameters()[1];
		if (SmtSortUtils.isNumericSort(lhs.getSort())) {
			return List.of(SmtUtils.leq(script, lhs, rhs), SmtUtils.geq(script, lhs, rhs));
		}
		if (SmtSortUtils.isBitvecSort(lhs.getSort())) {
			return List.of(SmtUtils.bvule(script, lhs, rhs), SmtUtils.bvuge(script, lhs, rhs),
					SmtUtils.bvsle(script, lhs, rhs), SmtUtils.bvsge(script, lhs, rhs));
		}
		return List.of();
	}
}
