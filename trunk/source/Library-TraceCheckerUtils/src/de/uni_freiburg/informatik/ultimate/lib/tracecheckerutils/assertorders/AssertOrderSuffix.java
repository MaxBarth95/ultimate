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
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;

/**
 * Assert the suffix of the trace from the last loop iteration on first: let p be the last position whose source
 * location occurs more than once in the trace (normally the loop exit) and q the previous position with the same
 * source location (the last loop guard). The first partition is q..n-1, the second the rest (initialization and the
 * earlier unrollings).
 *
 * If the last iteration, the loop exit and the error check are contradictory on their own, the counting reason
 * (which needs the initialization) is never asserted. Found from an LLM answer on
 * {@code loop-acceleration/diamond_1-1}. On the first repeated trace of
 * {@code product-lines/minepump_spec4_product59} this order gives a perfect interpolant sequence and none of the
 * other orders does.
 */
public class AssertOrderSuffix<L extends IAction> implements IAssertOrder<L> {

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		final int start = suffixStart(trace);
		final Set<Integer> first = new HashSet<>();
		for (int i = start; i < trace.length(); i++) {
			first.add(i);
		}
		if (start == 0) {
			return List.of(first);
		}
		return List.of(first, AssertOrderUtils.getTraceDifference(trace, first));
	}

	private static <L> int suffixStart(final NestedWord<L> trace) {
		final Map<Object, Integer> sourceCount = new HashMap<>();
		for (int i = 0; i < trace.length(); i++) {
			final Object source = getSource(trace.getSymbol(i));
			if (source != null) {
				sourceCount.merge(source, 1, Integer::sum);
			}
		}
		int last = -1;
		for (int i = 0; i < trace.length(); i++) {
			final Object source = getSource(trace.getSymbol(i));
			if (source != null && sourceCount.get(source) > 1) {
				last = i;
			}
		}
		if (last < 0) {
			return 0;
		}
		final Object head = getSource(trace.getSymbol(last));
		for (int i = last - 1; i >= 0; i--) {
			if (head.equals(getSource(trace.getSymbol(i)))) {
				return i;
			}
		}
		return last;
	}

	private static Object getSource(final Object letter) {
		if (letter instanceof final IIcfgTransition<?> transition) {
			return transition.getSource();
		}
		return null;
	}
}
