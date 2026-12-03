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

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

/**
 * Turns an untrusted oracle answer into a valid order: a list of disjoint, non-empty batches that together contain
 * every position (or every conjunct) exactly once.
 *
 * <ol>
 * <li>Indices outside the trace and duplicates (a position named twice, also across batches) are dropped.</li>
 * <li>Batches that become empty are dropped.</li>
 * <li>All positions that the answer does not name are appended as the last batch (completion).</li>
 * </ol>
 *
 * Completion is what makes every answer sound: the batches are asserted one after another until the solver says
 * UNSAT, so a SAT result is only possible after the whole trace formula has been asserted.
 */
public final class OracleAnswerRepair {

	/**
	 * A repaired order.
	 *
	 * @param batches
	 *            disjoint, non-empty batches covering every element exactly once
	 * @param repairs
	 *            number of dropped elements (out of range, duplicate) and dropped empty batches
	 * @param completed
	 *            number of elements the answer did not name, appended as the last batch
	 */
	public record Repaired<E>(List<Set<E>> batches, int repairs, int completed) {
	}

	private OracleAnswerRepair() {
		// utility class
	}

	/**
	 * Repair and complete batches of trace positions for a trace of the given length.
	 */
	public static Repaired<Integer> repairLetterBatches(final List<List<Integer>> rawBatches,
			final int tracePositions) {
		final List<Integer> all = new ArrayList<>(tracePositions);
		for (int i = 0; i < tracePositions; i++) {
			all.add(i);
		}
		return repair(rawBatches, all);
	}

	/**
	 * Repair and complete batches of conjuncts.
	 *
	 * @param conjunctsPerPosition
	 *            for every trace position the number of its conjuncts
	 */
	public static Repaired<ConjunctId> repairConjunctBatches(final List<List<ConjunctId>> rawBatches,
			final int[] conjunctsPerPosition) {
		final List<ConjunctId> all = new ArrayList<>();
		for (int pos = 0; pos < conjunctsPerPosition.length; pos++) {
			for (int c = 0; c < conjunctsPerPosition[pos]; c++) {
				all.add(new ConjunctId(pos, c));
			}
		}
		return repair(rawBatches, all);
	}

	/**
	 * Project batches of conjuncts to batches of positions: every position goes into the batch in which one of its
	 * conjuncts is named first.
	 */
	public static List<List<Integer>> projectToPositions(final List<List<ConjunctId>> conjunctBatches) {
		if (conjunctBatches == null) {
			return Collections.emptyList();
		}
		final List<List<Integer>> result = new ArrayList<>();
		// a position with several named conjuncts is not a defect of the answer: keep only its first occurrence, so
		// that the repair counts only real defects (nulls, out-of-range positions)
		final Set<Integer> seen = new HashSet<>();
		for (final List<ConjunctId> batch : conjunctBatches) {
			final List<Integer> positions = new ArrayList<>();
			if (batch != null) {
				for (final ConjunctId id : batch) {
					if (id == null) {
						positions.add(null);
					} else if (seen.add(id.pos())) {
						positions.add(id.pos());
					}
				}
			}
			// a batch that names only positions of earlier batches is empty after projection, but not a defect
			if (!positions.isEmpty() || batch == null || batch.isEmpty()) {
				result.add(positions);
			}
		}
		return result;
	}

	private static <E> Repaired<E> repair(final List<List<E>> rawBatches, final List<E> universe) {
		final Set<E> remaining = new LinkedHashSet<>(universe);
		final List<Set<E>> batches = new ArrayList<>();
		int repairs = 0;
		if (rawBatches != null) {
			for (final List<E> rawBatch : rawBatches) {
				final Set<E> batch = new LinkedHashSet<>();
				if (rawBatch != null) {
					for (final E element : rawBatch) {
						if (element != null && remaining.remove(element)) {
							batch.add(element);
						} else {
							// out of range, null, or already named
							repairs++;
						}
					}
				}
				if (batch.isEmpty()) {
					repairs++;
				} else {
					batches.add(batch);
				}
			}
		}
		final int completed = remaining.size();
		if (!remaining.isEmpty()) {
			batches.add(remaining);
		}
		return new Repaired<>(batches, repairs, completed);
	}
}
