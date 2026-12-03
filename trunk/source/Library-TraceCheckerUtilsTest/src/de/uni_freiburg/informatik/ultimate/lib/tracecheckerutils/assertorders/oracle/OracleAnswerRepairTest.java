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

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswerRepair.Repaired;

/**
 * Every oracle answer must be turned into disjoint, non-empty batches that cover every position exactly once.
 */
public class OracleAnswerRepairTest {

	@Test
	public void validAnswerIsKept() {
		final Repaired<Integer> r = OracleAnswerRepair.repairLetterBatches(List.of(List.of(2, 3), List.of(0, 1)), 4);
		Assert.assertEquals(List.of(Set.of(2, 3), Set.of(0, 1)), r.batches());
		Assert.assertEquals(0, r.repairs());
		Assert.assertEquals(0, r.completed());
	}

	@Test
	public void missingPositionsAreAppended() {
		final Repaired<Integer> r = OracleAnswerRepair.repairLetterBatches(List.of(List.of(4)), 6);
		Assert.assertEquals(List.of(Set.of(4), Set.of(0, 1, 2, 3, 5)), r.batches());
		Assert.assertEquals(5, r.completed());
	}

	@Test
	public void outOfRangeAndDuplicatesAreDropped() {
		final List<List<Integer>> raw = List.of(Arrays.asList(1, -1, 7, 1, null), List.of(1, 2), List.of(9));
		final Repaired<Integer> r = OracleAnswerRepair.repairLetterBatches(raw, 3);
		// batch 1: keeps 1, drops -1, 7, the second 1, null; batch 2: drops 1, keeps 2; batch 3 becomes empty
		Assert.assertEquals(List.of(Set.of(1), Set.of(2), Set.of(0)), r.batches());
		Assert.assertEquals(4 + 1 + 1 + 1, r.repairs());
		Assert.assertEquals(1, r.completed());
	}

	@Test
	public void emptyAndNullAnswersMeanNotIncrementally() {
		final Set<Integer> all = Set.of(0, 1, 2);
		Assert.assertEquals(List.of(all), OracleAnswerRepair.repairLetterBatches(null, 3).batches());
		Assert.assertEquals(List.of(all), OracleAnswerRepair.repairLetterBatches(List.of(), 3).batches());
		final Repaired<Integer> r = OracleAnswerRepair.repairLetterBatches(Arrays.asList(null, List.of()), 3);
		Assert.assertEquals(List.of(all), r.batches());
		Assert.assertEquals(2, r.repairs());
	}

	@Test
	public void conjunctsAreRepairedAndCompleted() {
		final int[] conjunctsPerPosition = { 2, 1, 3 };
		final List<List<ConjunctId>> raw =
				List.of(List.of(new ConjunctId(2, 1), new ConjunctId(2, 3), new ConjunctId(0, 0)),
						List.of(new ConjunctId(5, 0), new ConjunctId(2, 1)));
		final Repaired<ConjunctId> r = OracleAnswerRepair.repairConjunctBatches(raw, conjunctsPerPosition);
		Assert.assertEquals(Set.of(new ConjunctId(2, 1), new ConjunctId(0, 0)), r.batches().get(0));
		Assert.assertEquals(Set.of(new ConjunctId(0, 1), new ConjunctId(1, 0), new ConjunctId(2, 0),
				new ConjunctId(2, 2)), r.batches().get(1));
		Assert.assertEquals(2, r.batches().size());
		// (2,3) out of range; second batch: (5,0) out of range, (2,1) duplicate, batch empty
		Assert.assertEquals(4, r.repairs());
		Assert.assertEquals(4, r.completed());
	}

	@Test
	public void projectionKeepsFirstBatchOfEachPosition() {
		final List<List<ConjunctId>> raw = List.of(List.of(new ConjunctId(1, 0)),
				List.of(new ConjunctId(0, 0), new ConjunctId(1, 1)));
		final Repaired<Integer> r =
				OracleAnswerRepair.repairLetterBatches(OracleAnswerRepair.projectToPositions(raw), 3);
		Assert.assertEquals(List.of(Set.of(1), Set.of(0), Set.of(2)), r.batches());
		// several conjuncts of one position are not a defect of the answer
		Assert.assertEquals(0, r.repairs());
		Assert.assertEquals(1, r.completed());
	}

	@Test
	public void projectionDropsBatchesThatOnlyRepeatPositions() {
		final List<List<ConjunctId>> raw = List.of(List.of(new ConjunctId(0, 0), new ConjunctId(0, 1)),
				List.of(new ConjunctId(0, 2)), List.of(new ConjunctId(1, 0)));
		final Repaired<Integer> r =
				OracleAnswerRepair.repairLetterBatches(OracleAnswerRepair.projectToPositions(raw), 2);
		Assert.assertEquals(List.of(Set.of(0), Set.of(1)), r.batches());
		Assert.assertEquals(0, r.repairs());
		Assert.assertEquals(0, r.completed());
	}

	/**
	 * Random answers: the result always partitions all positions.
	 */
	@Test
	public void randomAnswersArePartitions() {
		final Random random = new Random(42);
		for (int round = 0; round < 1000; round++) {
			final int length = 1 + random.nextInt(30);
			final List<List<Integer>> raw = new ArrayList<>();
			for (int b = random.nextInt(6); b > 0; b--) {
				final List<Integer> batch = new ArrayList<>();
				for (int i = random.nextInt(2 * length); i > 0; i--) {
					batch.add(random.nextInt(length + 10) - 5);
				}
				raw.add(batch);
			}
			final Repaired<Integer> r = OracleAnswerRepair.repairLetterBatches(raw, length);
			final Set<Integer> seen = new HashSet<>();
			int total = 0;
			for (final Set<Integer> batch : r.batches()) {
				Assert.assertFalse("empty batch", batch.isEmpty());
				total += batch.size();
				seen.addAll(batch);
			}
			Assert.assertEquals("batches not disjoint", seen.size(), total);
			Assert.assertEquals("not all positions covered", length, seen.size());
			for (final Integer pos : seen) {
				Assert.assertTrue(pos >= 0 && pos < length);
			}
		}
	}
}
