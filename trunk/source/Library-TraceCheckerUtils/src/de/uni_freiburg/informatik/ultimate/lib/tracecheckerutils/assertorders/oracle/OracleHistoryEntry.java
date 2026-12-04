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

import java.util.List;
import java.util.Set;

/**
 * One earlier trace check of the same path program, as shown to the oracle.
 *
 * @param sighting
 *            the sighting of the path program in which the trace check happened
 * @param module
 *            the strategy module that ran the trace check
 * @param order
 *            the assertion order that was used
 * @param tracePositions
 *            length of the trace
 * @param assertedPositions
 *            number of asserted positions
 * @param checkSats
 *            number of check-sat commands
 * @param perfect
 *            whether the module found a perfect interpolant sequence
 * @param interpolants
 *            the interpolant sequence, one entry per position "after position i (location): predicate"; null if not
 *            recorded (extended history off, or no interpolants)
 * @param unsatCore
 *            the unsat core, one entry per position "position i (source -> target): conjuncts"; null if the trace check
 *            did not obtain one (only SP/WP trace checks do)
 * @param batches
 *            the batches of positions in the order they were asserted (conjunct orders projected to positions; the
 *            first {@code checkSats} batches were asserted); null if not recorded
 */
public record OracleHistoryEntry(int sighting, String module, String order, int tracePositions,
		int assertedPositions, int checkSats, boolean perfect, List<String> interpolants, List<String> unsatCore,
		List<Set<Integer>> batches) {
}
