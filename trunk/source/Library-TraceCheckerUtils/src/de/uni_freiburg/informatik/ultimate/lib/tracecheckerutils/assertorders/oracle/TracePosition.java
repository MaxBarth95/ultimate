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

/**
 * One position of a trace, as it is shown to an assertion order oracle and written to the assertion order log.
 *
 * @param index
 *            position in the trace (0-based); this is the index the oracle answers with
 * @param kind
 *            "internal", "call" or "return"
 * @param statement
 *            the statements of the letter, as printed by the letter's toString
 * @param source
 *            the source location of the letter, or null if the letter is not an ICFG transition
 * @param target
 *            the target location of the letter, or null if the letter is not an ICFG transition
 * @param loopDepth
 *            loop depth of the position, computed from the repeated locations of the trace (see
 *            {@link de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderUtils#partitionStatementsAccordingDepth})
 */
public record TracePosition(int index, String kind, String statement, String source, String target, int loopDepth) {
}
