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

import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.ArrayList;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.TreeSet;

import de.uni_freiburg.informatik.ultimate.automata.Word;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderUtils;

/**
 * Text descriptions of traces for assertion order oracles and for the assertion order log.
 *
 * Everything here is built from the printed letters and locations, never from object identities, so that the same
 * trace gets the same description (and the same key) in every run of Ultimate on the same input.
 */
public final class TraceDescriptions {

	public static final String KIND_INTERNAL = "internal";
	public static final String KIND_CALL = "call";
	public static final String KIND_RETURN = "return";

	private static final int KEY_LENGTH_HEX = 16;

	private TraceDescriptions() {
		// utility class
	}

	/**
	 * Describe every position of the trace: kind, statement text, source and target location, and loop depth.
	 */
	public static <L extends IAction> List<TracePosition> describeTrace(final Counterexample<L> counterexample) {
		final NestedWord<L> word = counterexample.getWord();
		final int[] depth = new int[word.length()];
		if (counterexample.hasControlConfigurations()) {
			final Map<Integer, Set<Integer>> depth2Positions =
					AssertOrderUtils.partitionStatementsAccordingDepth(counterexample);
			for (final Entry<Integer, Set<Integer>> entry : depth2Positions.entrySet()) {
				for (final Integer pos : entry.getValue()) {
					depth[pos] = entry.getKey();
				}
			}
		}
		final List<TracePosition> result = new ArrayList<>(word.length());
		for (int i = 0; i < word.length(); i++) {
			final L letter = word.getSymbol(i);
			final String kind;
			if (word.isCallPosition(i)) {
				kind = KIND_CALL;
			} else if (word.isReturnPosition(i)) {
				kind = KIND_RETURN;
			} else {
				kind = KIND_INTERNAL;
			}
			result.add(new TracePosition(i, kind, String.valueOf(letter), getSource(letter), getTarget(letter),
					depth[i]));
		}
		return result;
	}

	/**
	 * Key of the path program of a trace: a hash of the <i>set</i> of its letters, where a letter is identified by
	 * its source location, its statements and its target location. Like
	 * {@code de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramCache}, it ignores
	 * order and multiplicity of letters; unlike the cache, it does not depend on object identity, so it is the same
	 * across runs.
	 */
	public static <L> String pathProgramKey(final Word<L> word) {
		final TreeSet<String> letters = new TreeSet<>();
		for (final L letter : word) {
			letters.add(getSource(letter) + "|" + letter + "|" + getTarget(letter));
		}
		return sha256Prefix(String.join("\n", letters));
	}

	/**
	 * @return the first 16 hex digits of the SHA-256 hash of the given text
	 */
	public static String sha256Prefix(final String text) {
		try {
			final MessageDigest md = MessageDigest.getInstance("SHA-256");
			final byte[] digest = md.digest(text.getBytes(StandardCharsets.UTF_8));
			return HexFormat.of().formatHex(digest).substring(0, KEY_LENGTH_HEX);
		} catch (final NoSuchAlgorithmException e) {
			throw new AssertionError("SHA-256 is always available", e);
		}
	}

	private static String getSource(final Object letter) {
		if (letter instanceof final IIcfgTransition<?> transition && transition.getSource() != null) {
			return transition.getSource().toString();
		}
		return null;
	}

	private static String getTarget(final Object letter) {
		if (letter instanceof final IIcfgTransition<?> transition && transition.getTarget() != null) {
			return transition.getTarget().toString();
		}
		return null;
	}
}
