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

import java.util.List;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;

/**
 * What one run of {@link de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.AnnotateAndAsserter}
 * did: which order it used, which batches it built, how many of them it asserted and what the solver answered.
 *
 * @param order
 *            name of the assertion order that was used in the end (e.g. the fallback if the oracle failed)
 * @param requestedOrder
 *            name of the assertion order that was requested
 * @param batches
 *            the batches of trace positions, in assertion order (after repair and completion)
 * @param checkSats
 *            number of check-sat commands issued
 * @param assertedPositions
 *            number of trace positions asserted before the solver answered UNSAT (or all of them)
 * @param tracePositions
 *            length of the trace
 * @param result
 *            the satisfiability of the asserted part of the trace formula
 * @param oracleReason
 *            free-text reason given by the oracle, or null
 */
public record AssertOrderReport(String order, String requestedOrder, List<Set<Integer>> batches, int checkSats,
		int assertedPositions, int tracePositions, LBool result, String oracleReason) {
}
