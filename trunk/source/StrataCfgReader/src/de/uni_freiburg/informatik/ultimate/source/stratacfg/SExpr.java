/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCfgReader plug-in.
 *
 * The ULTIMATE StrataCfgReader plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCfgReader plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCfgReader plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCfgReader plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCfgReader plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacfg;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

/**
 * An S-expression of SMT-LIB text: an atom (a symbol, numeral, keyword or string literal) or a list. Each knows where
 * it is in the text, so that a subterm can be handed to a term parser as text.
 */
final class SExpr {
	private final String mText;
	private final int mStart;
	private final int mEnd;
	private final List<SExpr> mChildren;

	private SExpr(final String text, final int start, final int end, final List<SExpr> children) {
		mText = text;
		mStart = start;
		mEnd = end;
		mChildren = children;
	}

	/**
	 * Parses exactly one S-expression.
	 *
	 * @throws IllegalArgumentException
	 *             if the text is not one S-expression
	 */
	static SExpr parse(final String text) {
		final int[] position = { skip(text, 0) };
		final SExpr result = parse(text, position);
		if (skip(text, position[0]) != text.length()) {
			throw new IllegalArgumentException("text after the end");
		}
		return result;
	}

	private static SExpr parse(final String text, final int[] position) {
		final int start = position[0];
		if (start >= text.length()) {
			throw new IllegalArgumentException("unexpected end");
		}
		final char c = text.charAt(start);
		if (c == ')') {
			throw new IllegalArgumentException("unexpected )");
		}
		if (c == '(') {
			final List<SExpr> children = new ArrayList<>();
			int i = skip(text, start + 1);
			while (i < text.length() && text.charAt(i) != ')') {
				position[0] = i;
				children.add(parse(text, position));
				i = skip(text, position[0]);
			}
			if (i >= text.length()) {
				throw new IllegalArgumentException("missing )");
			}
			position[0] = i + 1;
			return new SExpr(text, start, i + 1, Collections.unmodifiableList(children));
		}
		int end;
		if (c == '|') {
			end = text.indexOf('|', start + 1);
			if (end < 0) {
				throw new IllegalArgumentException("missing |");
			}
			end++;
		} else if (c == '"') {
			end = start + 1;
			while (true) {
				if (end >= text.length()) {
					throw new IllegalArgumentException("missing \"");
				}
				if (text.charAt(end) == '"') {
					if (end + 1 < text.length() && text.charAt(end + 1) == '"') {
						end += 2;
						continue;
					}
					end++;
					break;
				}
				end++;
			}
		} else {
			end = start;
			while (end < text.length() && !Character.isWhitespace(text.charAt(end))
					&& "()|\";".indexOf(text.charAt(end)) < 0) {
				end++;
			}
		}
		position[0] = end;
		return new SExpr(text, start, end, null);
	}

	/** The position of the first character at or after {@code i} that is no white space or comment. */
	private static int skip(final String text, final int i) {
		int j = i;
		while (j < text.length()) {
			if (Character.isWhitespace(text.charAt(j))) {
				j++;
			} else if (text.charAt(j) == ';') {
				final int end = text.indexOf('\n', j);
				j = end < 0 ? text.length() : end + 1;
			} else {
				break;
			}
		}
		return j;
	}

	boolean isAtom() {
		return mChildren == null;
	}

	/** The atom, or null for a list. */
	String atom() {
		return isAtom() ? text() : null;
	}

	/** The children of a list; empty for an atom. */
	List<SExpr> children() {
		return isAtom() ? List.of() : mChildren;
	}

	SExpr child(final int i) {
		return children().get(i);
	}

	int size() {
		return children().size();
	}

	/** The text of this S-expression. */
	String text() {
		return mText.substring(mStart, mEnd);
	}

	@Override
	public String toString() {
		return text();
	}
}
