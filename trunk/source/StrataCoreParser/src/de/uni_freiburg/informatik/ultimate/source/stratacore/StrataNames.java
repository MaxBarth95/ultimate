/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCoreParser plug-in.
 *
 * The ULTIMATE StrataCoreParser plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCoreParser plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCoreParser plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCoreParser plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCoreParser plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacore;

import java.util.regex.Matcher;
import java.util.regex.Pattern;

/**
 * Undoes the renaming of Strata names that strataToBoogie applies (see its README, "Identifiers"), for Boogie
 * identifiers that are not in the identifier table of the source map.
 *
 * The exporter keeps {@code A-Z a-z 0-9 _}, writes every other character as {@code $HH} or {@code $UHHHHHH}, and adds
 * the suffix {@code $k} to Boogie keywords. Names it generates add {@code $} and a lower-case letter: {@code x$v2} (a
 * further variable named {@code x}), {@code x$in} (the entry value of {@code inout x}), {@code P$body},
 * {@code lemma$L}. An escaped name never contains {@code $} followed by a lower-case letter, so these can be told
 * apart.
 */
public final class StrataNames {

	private static final Pattern GENERATED_SUFFIX = Pattern.compile("\\$(?:k|in|body|v[0-9]+)$");
	private static final String LEMMA_PREFIX = "lemma$";
	private static final String INOUT_ENTRY_SUFFIX = "$in";
	private static final Pattern ESCAPE = Pattern.compile("\\$U([0-9A-F]{6})|\\$([0-9A-F]{2})");

	private StrataNames() {
		// utility class
	}

	/**
	 * @return the Strata name of a Boogie identifier: generated suffixes ({@code $k}, {@code $vN}, {@code $in},
	 *         {@code $body}) and the prefix {@code lemma$} are dropped, and escaped characters are restored. Other
	 *         names, e.g. those of the exporter's helper functions ({@code $abs}), stay as they are.
	 */
	public static String decode(final String boogieName) {
		String name = boogieName;
		while (true) {
			final Matcher m = GENERATED_SUFFIX.matcher(name);
			if (!m.find() || m.start() == 0) {
				break;
			}
			name = name.substring(0, m.start());
		}
		if (name.startsWith(LEMMA_PREFIX) && name.length() > LEMMA_PREFIX.length()) {
			name = name.substring(LEMMA_PREFIX.length());
		}
		return unescape(name);
	}

	/**
	 * @return whether the Boogie identifier is the entry value of an {@code inout} parameter ({@code x$in}, possibly
	 *         followed by {@code $vN}), i.e., Strata's {@code old x}
	 */
	public static boolean isInoutEntry(final String boogieName) {
		String name = boogieName;
		while (true) {
			if (name.endsWith(INOUT_ENTRY_SUFFIX) && name.length() > INOUT_ENTRY_SUFFIX.length()) {
				return true;
			}
			final Matcher m = GENERATED_SUFFIX.matcher(name);
			if (!m.find() || m.start() == 0) {
				return false;
			}
			name = name.substring(0, m.start());
		}
	}

	/**
	 * @return {@code s} with each {@code $HH} and {@code $UHHHHHH} replaced by the character it stands for
	 */
	public static String unescape(final String s) {
		if (s.indexOf('$') < 0) {
			return s;
		}
		final Matcher m = ESCAPE.matcher(s);
		final StringBuilder sb = new StringBuilder();
		while (m.find()) {
			final String hex = m.group(1) != null ? m.group(1) : m.group(2);
			final int codePoint = Integer.parseInt(hex, 16);
			final String replacement =
					Character.isValidCodePoint(codePoint) ? new String(Character.toChars(codePoint)) : m.group();
			m.appendReplacement(sb, Matcher.quoteReplacement(replacement));
		}
		m.appendTail(sb);
		return sb.toString();
	}
}
