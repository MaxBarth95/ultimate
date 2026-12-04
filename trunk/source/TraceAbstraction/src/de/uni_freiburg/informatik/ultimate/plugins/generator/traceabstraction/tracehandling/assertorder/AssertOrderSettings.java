/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.assertorder;

import java.util.ArrayList;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrderType;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer;

/**
 * All settings for assertion orders, the assertion order oracle and the assertion order log.
 *
 * @param logFile
 *            file for the assertion order log, or null if the log is off
 * @param logPathPrograms
 *            whether the log contains the Boogie path programs
 * @param sequence
 *            the configured modulation sequence, or an empty list if the strategies' defaults are used
 * @param sequenceRepeatsLast
 *            if true, sightings after the end of the sequence use its last entry; otherwise the sequence cycles
 * @param oracleKind
 *            where oracle answers come from
 * @param oracleCommand
 *            command for {@link AssertOrderOracleKind#EXTERNAL_PROCESS}, or null
 * @param answerFile
 *            file of recorded answers, or null
 * @param oracleTimeoutSeconds
 *            timeout per oracle call
 * @param fallback
 *            order used if the oracle gives no usable answer
 * @param candidates
 *            orders the oracle may pick from
 * @param oracleIncludesPathProgram
 *            whether requests contain the Boogie path program
 * @param oracleExtendedHistory
 *            whether history entries contain interpolants and (if available) unsat cores
 * @param oracleHistoryBatches
 *            whether history entries contain the batches of positions of the earlier order
 * @param randomSeed
 *            seed for {@link AssertOrderOracleKind#RANDOM}
 */
public record AssertOrderSettings(String logFile, boolean logPathPrograms, List<AssertCodeBlockOrderType> sequence,
		boolean sequenceRepeatsLast, AssertOrderOracleKind oracleKind, String oracleCommand, String answerFile, int oracleTimeoutSeconds,
		AssertCodeBlockOrderType fallback, List<AssertCodeBlockOrderType> candidates,
		boolean oracleIncludesPathProgram, boolean oracleExtendedHistory, boolean oracleHistoryBatches,
		int randomSeed) {

	/** Suffix of the modulation sequence that makes its last entry repeat instead of cycling. */
	public static final String REPEAT_LAST = "...";

	public static AssertOrderSettings fromPreferences(final IPreferenceProvider prefs) {
		AssertCodeBlockOrderType fallback = prefs.getEnum(
				TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_FALLBACK,
				AssertCodeBlockOrderType.class);
		if (fallback.isOracleOrder()) {
			fallback = AssertCodeBlockOrderType.NOT_INCREMENTALLY;
		}
		final List<AssertCodeBlockOrderType> candidates = parseOrderList(
				prefs.getString(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_CANDIDATES),
				TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_CANDIDATES);
		if (candidates.stream().anyMatch(AssertCodeBlockOrderType::isOracleOrder)) {
			throw new IllegalArgumentException(
					TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_CANDIDATES
							+ " must not contain LLM_* orders");
		}
		String sequenceText = prefs.getString(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_SEQUENCE);
		sequenceText = sequenceText == null ? "" : sequenceText.trim();
		final boolean repeatsLast = sequenceText.endsWith(REPEAT_LAST);
		if (repeatsLast) {
			sequenceText = sequenceText.substring(0, sequenceText.length() - REPEAT_LAST.length());
		}
		return new AssertOrderSettings(
				blankToNull(prefs.getString(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_LOG_FILE)),
				prefs.getBoolean(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_LOG_PATH_PROGRAMS),
				parseOrderList(sequenceText, TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_SEQUENCE),
				repeatsLast,
				prefs.getEnum(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE,
						AssertOrderOracleKind.class),
				blankToNull(prefs.getString(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_COMMAND)),
				blankToNull(
						prefs.getString(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_ANSWER_FILE)),
				prefs.getInt(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_TIMEOUT), fallback,
				candidates,
				prefs.getBoolean(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_PATH_PROGRAM),
				prefs.getBoolean(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_EXTENDED_HISTORY),
				prefs.getBoolean(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_HISTORY_BATCHES),
				prefs.getInt(TraceAbstractionPreferenceInitializer.LABEL_ASSERT_ORDER_ORACLE_SEED));
	}

	/**
	 * Parse a comma- (or whitespace-) separated list of {@link AssertCodeBlockOrderType} names.
	 *
	 * @throws IllegalArgumentException
	 *             if a name is not an assertion order
	 */
	public static List<AssertCodeBlockOrderType> parseOrderList(final String text, final String settingName) {
		final List<AssertCodeBlockOrderType> result = new ArrayList<>();
		if (text == null) {
			return result;
		}
		for (final String token : text.split("[,\\s]+")) {
			if (token.isEmpty()) {
				continue;
			}
			try {
				result.add(AssertCodeBlockOrderType.valueOf(token));
			} catch (final IllegalArgumentException e) {
				throw new IllegalArgumentException(
						"Setting \"" + settingName + "\": " + token + " is not an assertion order", e);
			}
		}
		return result;
	}

	public boolean usesOracleOrders(final AssertCodeBlockOrderType singleOrder) {
		return singleOrder.isOracleOrder() || sequence.stream().anyMatch(AssertCodeBlockOrderType::isOracleOrder);
	}

	private static String blankToNull(final String s) {
		return s == null || s.isBlank() ? null : s.trim();
	}
}
