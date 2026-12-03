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
 * What the CEGAR loop knows about the path program when it asks for an oracle order: everything in an
 * {@link OracleRequest} except the trace itself (which only the trace check knows).
 *
 * @param pathProgramKey
 *            text-based key of the path program, see {@link TraceDescriptions#pathProgramKey}
 * @param sighting
 *            how often the path program has been seen, including this time
 * @param candidates
 *            the orders the oracle may pick from (mode {@link OracleMode#PICK})
 * @param history
 *            earlier trace checks of this path program (from earlier sightings only)
 * @param pathProgram
 *            the path program as Boogie text, or null
 */
public record OracleContext(String pathProgramKey, int sighting, List<String> candidates,
		List<OracleHistoryEntry> history, String pathProgram) {
}
