/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtilsTest Library.
 *
 * The ULTIMATE TraceCheckerUtilsTest Library is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtilsTest Library is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the
 * ULTIMATE TraceCheckerUtilsTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE TraceCheckerUtilsTest Library,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the licensors of the
 * ULTIMATE TraceCheckerUtilsTest Library grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.junit.Assert;
import org.junit.Test;

/**
 * The loop analysis shared by the location-based assertion orders, and the batches of {@link AssertOrderGrowingSuffix}
 * and {@link AssertOrderLoopByLoop}: every partition must cover each position of the trace exactly once.
 */
public class AssertOrderLoopsTest {

	/** init, a loop with head H and body B (4 head visits), exit, error. */
	private static final List<String> ONE_LOOP = List.of("S", "I", "M", "H", "B", "H", "B", "H", "B", "H", "E", "F");

	/** init, loop 1 (head H1), straight-line code G, loop 2 (head H2), error. */
	private static final List<String> TWO_LOOPS = List.of("S", "H1", "B1", "H1", "B1", "H1", "G", "H2", "B2", "H2", "E");

	@Test
	public void loopHeadsRunsAndExits() {
		final AssertOrderLoops loops = new AssertOrderLoops(ONE_LOOP);
		Assert.assertEquals(List.of("H"), loops.getHeads());
		Assert.assertEquals(List.of(3, 5, 7, 9), loops.getHeadOccurrences());
		Assert.assertEquals(Set.of(9), loops.getExits());
		Assert.assertTrue(loops.isInside(4));
		Assert.assertFalse(loops.isInside(9));
		Assert.assertFalse(loops.isInside(2));
		Assert.assertEquals(1, loops.getTopSpans().size());
		Assert.assertArrayEquals(new int[] { 3, 9 }, loops.getTopSpans().get(0));
	}

	@Test
	public void outerLocationSplitsRuns() {
		// inner head I is visited in two iterations of the outer loop O
		final List<String> nested = List.of("S", "O", "I", "X", "I", "X", "I", "O", "I", "X", "I", "E");
		final AssertOrderLoops loops = new AssertOrderLoops(nested);
		Assert.assertEquals(List.of("O", "I"), loops.getHeads());
		Assert.assertEquals(Set.of(7, 6, 10), loops.getExits());
		// the inner run after the last visit of O is not nested in a run of O
		Assert.assertEquals(2, loops.getTopSpans().size());
		Assert.assertArrayEquals(new int[] { 1, 7 }, loops.getTopSpans().get(0));
		Assert.assertArrayEquals(new int[] { 8, 10 }, loops.getTopSpans().get(1));
	}

	@Test
	public void growingSuffix() {
		final List<Set<Integer>> partition = complete(ONE_LOOP.size(),
				AssertOrderGrowingSuffix.batches(new AssertOrderLoops(ONE_LOOP).getHeadOccurrences(), ONE_LOOP.size()));
		Assert.assertEquals(List.of(Set.of(7, 8, 9, 10, 11), Set.of(5, 6), Set.of(3, 4), Set.of(0, 1, 2)), partition);
		assertCoversEachPositionOnce(partition, ONE_LOOP.size());
	}

	@Test
	public void loopByLoop() {
		final List<Set<Integer>> partition = complete(TWO_LOOPS.size(),
				AssertOrderLoopByLoop.batches(new AssertOrderLoops(TWO_LOOPS).getTopSpans(), TWO_LOOPS.size()));
		Assert.assertEquals(List.of(Set.of(7, 8, 9, 10), Set.of(6), Set.of(1, 2, 3, 4, 5), Set.of(0)), partition);
		assertCoversEachPositionOnce(partition, TWO_LOOPS.size());
	}

	@Test
	public void manyLoopsAreCapped() {
		final List<String> sources = new ArrayList<>();
		sources.add("S");
		for (int k = 0; k < 8; k++) {
			sources.addAll(List.of("H" + k, "B" + k, "H" + k, "G" + k));
		}
		sources.add("E");
		final AssertOrderLoops loops = new AssertOrderLoops(sources);
		final List<Set<Integer>> lbl =
				complete(sources.size(), AssertOrderLoopByLoop.batches(loops.getTopSpans(), sources.size()));
		Assert.assertEquals(11, lbl.size());
		assertCoversEachPositionOnce(lbl, sources.size());
		final List<Set<Integer>> gs =
				complete(sources.size(), AssertOrderGrowingSuffix.batches(loops.getHeadOccurrences(), sources.size()));
		Assert.assertTrue(gs.size() <= 11);
		assertCoversEachPositionOnce(gs, sources.size());
	}

	@Test
	public void noLoopGivesOneBatch() {
		final List<String> straight = List.of("A", "B", "C");
		final AssertOrderLoops loops = new AssertOrderLoops(straight);
		Assert.assertEquals(List.of(Set.of(0, 1, 2)),
				complete(3, AssertOrderGrowingSuffix.batches(loops.getHeadOccurrences(), 3)));
		Assert.assertEquals(List.of(Set.of(0, 1, 2)), complete(3, AssertOrderLoopByLoop.batches(loops.getTopSpans(), 3)));
	}

	@Test
	public void completeBatchesDropsDuplicatesAndEmptyBatches() {
		final List<Set<Integer>> partition =
				AssertOrderUtils.completeBatches(5, List.of(List.of(3, 1), List.of(), List.of(1, 4, 7)));
		Assert.assertEquals(List.of(Set.of(1, 3), Set.of(4), Set.of(0, 2)), partition);
		assertCoversEachPositionOnce(partition, 5);
	}

	private static List<Set<Integer>> complete(final int n, final List<List<Integer>> batches) {
		return AssertOrderUtils.completeBatches(n, batches);
	}

	private static void assertCoversEachPositionOnce(final List<Set<Integer>> partition, final int n) {
		final Set<Integer> seen = new HashSet<>();
		for (final Set<Integer> batch : partition) {
			Assert.assertFalse("empty batch", batch.isEmpty());
			for (final Integer pos : batch) {
				Assert.assertTrue("position " + pos + " twice", seen.add(pos));
				Assert.assertTrue("position " + pos + " out of range", pos >= 0 && pos < n);
			}
		}
		Assert.assertEquals(n, seen.size());
	}
}
