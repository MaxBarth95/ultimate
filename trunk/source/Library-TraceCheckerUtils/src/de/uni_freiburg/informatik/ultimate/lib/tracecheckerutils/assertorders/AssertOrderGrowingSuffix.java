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
import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;

/**
 * Assert suffixes of the trace that double in length, from the error backward. The cut points are the visits of loop
 * heads ({@link AssertOrderLoops}), latest first: c0 &gt; c1 &gt; c2 &gt; ... (c0 is normally the last loop exit). The
 * first batch is the suffix from c1 (the last iteration, the exit and the error check, i.e., the first batch of
 * {@link AssertOrderSuffix} for a single loop), then the positions from c2 to c1, from c4 to c2, from c8 to c4, and so
 * on, at most {@value #MAX_BATCHES} batches, the last one reaching back to the first loop-head visit. The
 * initialization before the first loop-head visit comes last. A trace without a loop head visited twice is asserted
 * at once.
 *
 * A counting reason needs the initialization ({@code x := 0}, so {@code x = k} after k iterations); a suffix that does
 * not reach the initialization can only hold local reasons, which hold for any start state of the suffix and are what
 * an inductive invariant captures. {@link AssertOrderSuffix} stops after one iteration and then asserts everything; a
 * local reason that needs the last 2, 3 or 5 iterations (period-2 loops, interleaved updates, the last outer iteration
 * of a nested loop) is found here with O(log n) check-sat calls, in a suffix at most twice as long as the shortest
 * unsatisfiable one. Ported from the Python prototype {@code growing_suffix_oracle.py} (LETTER mode) of the
 * order-sensitivity experiment (2026-12-04); generalizes the suffix answer that is perfect on
 * {@code loop-acceleration/diamond_1-1}.
 */
public class AssertOrderGrowingSuffix<L extends IAction> implements IAssertOrder<L> {
	private static final int MAX_BATCHES = 10;

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		return AssertOrderUtils.completeBatches(trace.length(),
				batches(AssertOrderLoops.of(trace).getHeadOccurrences(), trace.length()));
	}

	/**
	 * The batches (without the rest) for the given ascending loop-head visits of a trace of length n.
	 */
	static List<List<Integer>> batches(final List<Integer> headOccurrences, final int n) {
		final List<Integer> cuts = new ArrayList<>(headOccurrences);
		Collections.reverse(cuts);
		final List<List<Integer>> result = new ArrayList<>();
		if (cuts.size() < 2) {
			result.add(range(0, n));
			return result;
		}
		int end = n;
		int k = 1;
		while (k < cuts.size() && result.size() < MAX_BATCHES) {
			final int start = cuts.get(k);
			result.add(range(start, end));
			end = start;
			k *= 2;
		}
		final int lastCut = cuts.get(cuts.size() - 1);
		if (result.size() < MAX_BATCHES && end > lastCut) {
			result.add(range(lastCut, end));
		}
		return result;
	}

	private static List<Integer> range(final int from, final int to) {
		final List<Integer> result = new ArrayList<>();
		for (int i = from; i < to; i++) {
			result.add(i);
		}
		return result;
	}
}
