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
 * Assert one loop at a time, from the last loop backward, and the initialization last. The trace is cut at the
 * top-level loop runs ({@link AssertOrderLoops}; nested and overlapping runs are merged) into
 * {@code init L1 gap1 L2 gap2 ... Lr tail}. The first batch is {@code Lr tail} (the last loop with all its unrollings,
 * its exit, and the error check), then one batch per segment going backward: {@code gap(r-1)}, {@code L(r-1)}, ...,
 * {@code gap1}, {@code L1}, at most {@value #MAX_BATCHES} batches (the oldest segments are merged). The initialization
 * before the first loop comes last. A trace without a loop is asserted at once.
 *
 * In a multi-phase program an earlier loop can carry its own counting reason (a counter from a constant to a bound, or
 * trip counts linked between phases), while the last loop, its exit and the error check are contradictory on their
 * own or together with the straight-line code before the last loop, which often re-initializes the error variables.
 * Asserting segment by segment exposes the reason that needs the fewest earlier phases. For a single loop this is
 * "initialization last": every unrolling, the exit and the error check, but not {@code x := 0}, so the counting reason
 * is gone while every local reason of any length is present (complementing {@link AssertOrderGrowingSuffix}, which may
 * cut a long local reason at a power-of-two boundary). Ported from the Python prototype {@code loop_by_loop_oracle.py}
 * (LETTER mode) of the order-sensitivity experiment (2026-12-04).
 */
public class AssertOrderLoopByLoop<L extends IAction> implements IAssertOrder<L> {
	private static final int MAX_BATCHES = 10;

	@Override
	public List<Set<Integer>> partition(final Counterexample<L> counterexample) {
		final NestedWord<L> trace = counterexample.getWord();
		return AssertOrderUtils.completeBatches(trace.length(),
				batches(AssertOrderLoops.of(trace).getTopSpans(), trace.length()));
	}

	/**
	 * The batches (without the rest) for the given top-level loop spans of a trace of length n.
	 */
	static List<List<Integer>> batches(final List<int[]> spans, final int n) {
		final List<List<Integer>> result = new ArrayList<>();
		if (spans.isEmpty()) {
			result.add(range(0, n));
			return result;
		}
		// segments [start, end), going backward
		final List<int[]> segments = new ArrayList<>();
		int end = n;
		for (int k = spans.size() - 1; k >= 0; k--) {
			final int s = spans.get(k)[0];
			final int e = spans.get(k)[1];
			if (e + 1 < end && !segments.isEmpty()) {
				// the gap after this loop (before the next one)
				segments.add(new int[] { e + 1, end });
				end = e + 1;
			}
			segments.add(new int[] { s, end });
			end = s;
		}
		for (int k = 0; k < Math.min(segments.size(), MAX_BATCHES - 1); k++) {
			result.add(range(segments.get(k)[0], segments.get(k)[1]));
		}
		if (segments.size() >= MAX_BATCHES) {
			final int lo = segments.get(segments.size() - 1)[0];
			result.add(range(lo, segments.get(MAX_BATCHES - 2)[0]));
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
