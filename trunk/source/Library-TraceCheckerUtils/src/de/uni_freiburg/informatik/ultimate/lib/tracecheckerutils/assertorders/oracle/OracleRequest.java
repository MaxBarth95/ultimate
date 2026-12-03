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

/**
 * A request to an assertion order oracle.
 *
 * @param mode
 *            what kind of answer is expected
 * @param context
 *            what the CEGAR loop knows about the path program
 * @param trace
 *            the indexed trace
 * @param conjuncts
 *            for {@link OracleMode#CONJUNCT}: the conjuncts of each trace position as text (empty list for
 *            positions whose conjuncts cannot be ordered, e.g. calls); null for the other modes
 */
public record OracleRequest(OracleMode mode, OracleContext context, List<TracePosition> trace,
		List<List<String>> conjuncts) {
}
