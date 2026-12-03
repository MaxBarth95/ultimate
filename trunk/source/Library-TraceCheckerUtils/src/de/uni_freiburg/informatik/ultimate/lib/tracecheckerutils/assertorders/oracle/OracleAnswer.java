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
 * An answer of an assertion order oracle. An answer is either a failure (no usable answer, {@link #error()} is not
 * null) or carries the field of its mode. Nothing in an answer is trusted: indices are checked and completed by
 * {@link OracleAnswerRepair}.
 *
 * @param choice
 *            for {@link OracleMode#PICK}: the name of the chosen order
 * @param batches
 *            for {@link OracleMode#LETTER}: batches of trace positions
 * @param conjunctBatches
 *            for {@link OracleMode#CONJUNCT}: batches of conjuncts
 * @param reason
 *            optional free text; only logged
 * @param error
 *            why there is no usable answer, or null
 */
public record OracleAnswer(String choice, List<List<Integer>> batches, List<List<ConjunctId>> conjunctBatches,
		String reason, String error) {

	public static OracleAnswer failure(final String error) {
		return new OracleAnswer(null, null, null, null, error);
	}

	public boolean isFailure() {
		return error != null;
	}
}
