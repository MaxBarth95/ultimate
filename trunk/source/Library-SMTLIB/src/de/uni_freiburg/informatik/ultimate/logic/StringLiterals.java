/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of SMTInterpol.
 *
 * SMTInterpol is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * SMTInterpol is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with SMTInterpol.  If not, see <http://www.gnu.org/licenses/>.
 */
package de.uni_freiburg.informatik.ultimate.logic;

/**
 * String literals of the SMT-LIB 2.6 theory of strings (theory {@code Strings}, version 2020).
 *
 * The value of a {@link QuotedObject} of a string literal is the text between the quotes, with a doubled quote
 * {@code ""} already read as one quote. This class reads that text as the theory does and writes it back in one
 * canonical form, so that two literals denote the same string exactly if their canonical texts are equal.
 *
 * <ul>
 * <li>Reading: a backslash, {@code u} and four hex digits, or a backslash, {@code u} and one to five hex digits in
 * braces with a value at most {@link #MAX_CODE_POINT}, is an escape sequence for one character. Every other character
 * stands for itself, a backslash too. An escape is read once: the backslash it produces does not start another
 * escape.</li>
 * <li>An ASCII character written as is, a control character included, stands for itself. A character outside ASCII
 * (above 0x7F) written as is has no agreed meaning: z3 reads its UTF-8 bytes as several characters, cvc5 rejects it.
 * Such a literal is rejected; it must use an escape sequence.</li>
 * <li>Writing: the printable ASCII characters 0x20 to 0x7E except the backslash stand for themselves; every other
 * character, the backslash included, is written as a backslash, {@code u} and its hex digits in braces, lowercase and
 * without leading zeros. The canonical text therefore has no raw backslash, and reading it gives back the same
 * characters.</li>
 * </ul>
 *
 * The canonical literal is a {@link QuotedObject} in SMT-LIB 2.5 syntax: it prints a quote as {@code ""}, which z3 and
 * cvc5 both read as SMT-LIB 2.6 does.
 */
public final class StringLiterals {

	/**
	 * The greatest character of the theory of strings.
	 */
	public static final int MAX_CODE_POINT = 0x2FFFF;

	private static final int MAX_RAW = 0x7F;
	private static final int FIRST_PRINTABLE = 0x20;
	private static final int LAST_PRINTABLE = 0x7E;
	private static final int MAX_BRACED_DIGITS = 5;
	private static final int UNBRACED_DIGITS = 4;

	private StringLiterals() {
		// static methods only
	}

	/**
	 * The canonical literal of a string literal.
	 *
	 * @param literal
	 *            a string literal as the parser read it
	 * @return a literal of the same string in canonical form; {@code literal} itself if it is canonical already
	 * @throws SMTLIBException
	 *             if the literal contains a character outside ASCII that is not written as an escape sequence
	 */
	public static QuotedObject canonical(final QuotedObject literal) {
		final String text = literal.getValue();
		final String canonical = encode(decode(text));
		if (canonical.equals(text) && literal.isSMTLIB25()) {
			return literal;
		}
		return new QuotedObject(canonical, true);
	}

	/**
	 * The characters of a string literal, as the theory of strings reads them.
	 *
	 * @param text
	 *            the text between the quotes, with {@code ""} already read as one quote
	 * @return the code points of the characters, each at most {@link #MAX_CODE_POINT}
	 * @throws SMTLIBException
	 *             if the text contains a character outside ASCII
	 */
	public static int[] decode(final String text) {
		final int[] result = new int[text.length()];
		int length = 0;
		int i = 0;
		while (i < text.length()) {
			final char c = text.charAt(i);
			if (c > MAX_RAW) {
				final int cp = text.codePointAt(i);
				throw new SMTLIBException(String.format(
						"String literal \"%s\" contains the character U+%04X outside ASCII written as is; %s", text, cp,
						cp <= MAX_CODE_POINT ? String.format("write it as \\u{%x}", cp)
								: "the theory of strings has no such character"));
			}
			if (c == '\\') {
				final int end = escapeEnd(text, i);
				if (end >= 0) {
					result[length++] = escapeValue(text, i, end);
					i = end;
					continue;
				}
			}
			result[length++] = c;
			i++;
		}
		return java.util.Arrays.copyOf(result, length);
	}

	/**
	 * The canonical text of a string.
	 *
	 * @param codePoints
	 *            the characters, each between 0 and {@link #MAX_CODE_POINT}
	 * @return the canonical text between the quotes; a quote in it is printed doubled by {@link QuotedObject}
	 * @throws IllegalArgumentException
	 *             if a character is outside the range of the theory
	 */
	public static String encode(final int[] codePoints) {
		final StringBuilder sb = new StringBuilder(codePoints.length);
		for (final int cp : codePoints) {
			if (cp < 0 || cp > MAX_CODE_POINT) {
				throw new IllegalArgumentException(
						String.format("Character %d is outside the theory of strings (0 to 0x%x)", cp, MAX_CODE_POINT));
			}
			if (cp >= FIRST_PRINTABLE && cp <= LAST_PRINTABLE && cp != '\\') {
				sb.append((char) cp);
			} else {
				sb.append("\\u{").append(Integer.toHexString(cp)).append('}');
			}
		}
		return sb.toString();
	}

	/**
	 * Where the escape sequence that starts at a backslash ends.
	 *
	 * @return the index after the escape sequence, or -1 if the backslash does not start one
	 */
	private static int escapeEnd(final String text, final int backslash) {
		int i = backslash + 1;
		if (i >= text.length() || text.charAt(i) != 'u') {
			return -1;
		}
		i++;
		if (i < text.length() && text.charAt(i) == '{') {
			final int firstDigit = i + 1;
			int j = firstDigit;
			while (j < text.length() && j - firstDigit < MAX_BRACED_DIGITS && isHexDigit(text.charAt(j))) {
				j++;
			}
			final int digits = j - firstDigit;
			if (digits == 0 || j >= text.length() || text.charAt(j) != '}') {
				return -1;
			}
			if (Integer.parseInt(text.substring(firstDigit, j), 16) > MAX_CODE_POINT) {
				return -1;
			}
			return j + 1;
		}
		if (i + UNBRACED_DIGITS > text.length()) {
			return -1;
		}
		for (int j = i; j < i + UNBRACED_DIGITS; j++) {
			if (!isHexDigit(text.charAt(j))) {
				return -1;
			}
		}
		return i + UNBRACED_DIGITS;
	}

	private static int escapeValue(final String text, final int backslash, final int end) {
		final int afterU = backslash + 2;
		if (text.charAt(afterU) == '{') {
			return Integer.parseInt(text.substring(afterU + 1, end - 1), 16);
		}
		return Integer.parseInt(text.substring(afterU, end), 16);
	}

	private static boolean isHexDigit(final char c) {
		return c >= '0' && c <= '9' || c >= 'a' && c <= 'f' || c >= 'A' && c <= 'F';
	}
}
