/*
 * Copyright (C) 2016 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2016 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling;

import java.util.Arrays;
import java.util.Collection;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.TermClassifier;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.RefinementStrategy;

/**
 * Provides static auxiliary methods for {@link RefinementStrategy}s.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 */
public class RefinementStrategyUtils {

	private RefinementStrategyUtils() {
		// do not instantiate utility classes
	}

	/**
	 * @return true iff classified term does contain {@link SmtUtils#FLOATINGPOINT_SORT}.
	 */
	public static boolean hasFloats(final TermClassifier tc) {
		return tc.getOccuringSortNames().contains(SmtSortUtils.FLOATINGPOINT_SORT);
	}

	/**
	 * @return true iff classified term does not contain {@link SmtUtils#FP_TO_IEEE_BV_EXTENSION} and does not contain
	 *         quantifiers.
	 */
	public static boolean hasNoQuantifiersNoBitvectorExtensions(final TermClassifier tc) {
		return !tc.getOccuringFunctionNames().contains(SmtUtils.FP_TO_IEEE_BV_EXTENSION)
				&& tc.getOccuringQuantifiers().isEmpty();
	}

	/**
	 * Sorts of SMT-LIB theories that Bitwuzla supports. It also supports uninterpreted sorts without parameters, but no
	 * integers, reals, strings, datatypes or parametric sorts.
	 */
	private static final Set<String> BITWUZLA_THEORY_SORTS = Set.of(SmtSortUtils.BOOL_SORT,
			SmtSortUtils.BITVECTOR_SORT, SmtSortUtils.FLOATINGPOINT_SORT, SmtSortUtils.ROUNDINGMODE_SORT,
			SmtSortUtils.ARRAY_SORT);

	/**
	 * @return true iff Bitwuzla supports all given sorts and their arguments.
	 */
	public static boolean isSupportedByBitwuzla(final Collection<Sort> sorts) {
		return sorts.stream().allMatch(RefinementStrategyUtils::isSupportedByBitwuzla);
	}

	private static boolean isSupportedByBitwuzla(final Sort sort) {
		final Sort realSort = sort.getRealSort();
		if (realSort.isInternal()) {
			if (!BITWUZLA_THEORY_SORTS.contains(realSort.getName())) {
				return false;
			}
		} else if (realSort.getSortSymbol().isDatatype() || realSort.getArguments().length > 0) {
			return false;
		}
		return isSupportedByBitwuzla(Arrays.asList(realSort.getArguments()));
	}

	/**
	 * @return true iff MathSAT supports all given sorts and their arguments: it rejects arrays whose index or value
	 *         sort is Bool ("Arrays with Bool as argument are not supported") and has no datatypes.
	 */
	public static boolean isSupportedByMathsat(final Collection<Sort> sorts) {
		return sorts.stream().allMatch(RefinementStrategyUtils::isSupportedByMathsat);
	}

	private static boolean isSupportedByMathsat(final Sort sort) {
		final Sort realSort = sort.getRealSort();
		if (realSort.isArraySort()
				&& Arrays.stream(realSort.getArguments()).anyMatch(s -> SmtSortUtils.isBoolSort(s.getRealSort()))) {
			return false;
		}
		if (!realSort.isInternal() && realSort.getSortSymbol().isDatatype()) {
			return false;
		}
		return isSupportedByMathsat(Arrays.asList(realSort.getArguments()));
	}
}
