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
import java.util.List;
import java.util.Set;

/**
 * Replaces the bit-vector overflow predicates of SMT-LIB 2.7 ({@code bvnego}, {@code bvuaddo}, {@code bvsaddo},
 * {@code bvumulo}, {@code bvsmulo}, {@code bvusubo}, {@code bvssubo}, {@code bvsdivo}), which Ultimate's term parser
 * does not know, by equivalent SMT-LIB 2.6 formulas. The replacement works on the text and needs no sorts: a
 * multiplication is compared in twice the width, built with {@code concat}.
 *
 * The conversions between bit-vectors and integers of SMT-LIB 2.7 are written with the symbols that the parser knows,
 * which the solver bridge sends to each solver in that solver's spelling: {@code (ubv_to_int x)} as {@code (bv2nat x)},
 * {@code ((_ int_to_bv n) i)} and the older {@code ((_ int2bv n) i)} as {@code ((_ nat2bv n) i)}, and
 * {@code (sbv_to_int x)} as {@code (- (* 2 (bv2nat x)) (bv2nat ((_ sign_extend 1) x)))}: the sign-extended x is
 * {@code 2^n} larger as an unsigned number than x if the sign bit is set, and equal otherwise.
 *
 * The character {@code (_ char #xH)} of the theory of strings (SMT-LIB 2.6), whose hexadecimal index the term parser
 * does not read, is written as the string literal of the same character, with the escape of SMT-LIB 2.6 (a backslash,
 * {@code u}, then the hexadecimal code point in braces). H has 1 to 5 hexadecimal digits, at most {@code #x2FFFF}.
 */
public final class Smt27Rewriter {

	private static final Set<String> PREDICATES =
			Set.of("bvnego", "bvuaddo", "bvsaddo", "bvumulo", "bvsmulo", "bvusubo", "bvssubo", "bvsdivo");
	private static final String UBV_TO_INT = "ubv_to_int";
	private static final String SBV_TO_INT = "sbv_to_int";
	private static final String BV2NAT = "bv2nat";
	private static final String NAT2BV = "nat2bv";
	/** The indexed symbols for integer to bit-vector, written as {@code nat2bv}. */
	private static final Set<String> INT_TO_BV = Set.of("int_to_bv", "int2bv");
	private static final String CHAR = "char";
	private static final int MAX_CHAR = 0x2FFFF;

	private Smt27Rewriter() {
		// static methods only
	}

	/**
	 * @return the term {@code text} without overflow predicates
	 * @throws IllegalArgumentException
	 *             if the text is no well-formed s-expression, or an overflow predicate has the wrong number of
	 *             arguments
	 */
	public static String rewrite(final String text) {
		if (PREDICATES.stream().noneMatch(text::contains) && INT_TO_BV.stream().noneMatch(text::contains)
				&& !text.contains(UBV_TO_INT) && !text.contains(SBV_TO_INT) && !text.contains(CHAR)) {
			return text;
		}
		final List<String> tokens = tokenize(text);
		final int[] position = { 0 };
		final Object tree = parse(tokens, position);
		if (position[0] != tokens.size()) {
			throw new IllegalArgumentException("Text after the term " + text);
		}
		final StringBuilder sb = new StringBuilder();
		print(rewrite(tree), sb);
		return sb.toString();
	}

	/** A tree is a token (a {@link String}) or a list of trees. */
	private static Object rewrite(final Object tree) {
		if (!(tree instanceof List<?>)) {
			return tree;
		}
		final List<Object> list = new ArrayList<>();
		for (final Object child : (List<?>) tree) {
			list.add(rewrite(child));
		}
		if (list.size() == 3 && "_".equals(list.get(0)) && CHAR.equals(list.get(1))) {
			return charLiteral(list.get(2));
		}
		if (list.size() == 3 && "_".equals(list.get(0)) && INT_TO_BV.contains(list.get(1))) {
			return List.of("_", NAT2BV, list.get(2));
		}
		if (list.size() == 2 && UBV_TO_INT.equals(list.get(0))) {
			return List.of(BV2NAT, list.get(1));
		}
		if (list.size() == 2 && SBV_TO_INT.equals(list.get(0))) {
			final String x = text(list.get(1));
			return "(- (* 2 (" + BV2NAT + " " + x + ")) (" + BV2NAT
					+ " ((_ sign_extend 1) " + x + ")))";
		}
		if (list.isEmpty() || !(list.get(0) instanceof String) || !PREDICATES.contains(list.get(0))) {
			return list;
		}
		final String predicate = (String) list.get(0);
		final int arity = "bvnego".equals(predicate) ? 1 : 2;
		if (list.size() != arity + 1) {
			throw new IllegalArgumentException(predicate + " needs " + arity + " arguments");
		}
		final String a = text(list.get(1));
		final String b = arity == 2 ? text(list.get(2)) : null;
		final String replacement = switch (predicate) {
		case "bvnego" -> negOverflow(a);
		case "bvsdivo" -> "(and " + negOverflow(a) + " (= " + b + " (bvnot (bvsub " + b + " " + b + "))))";
		case "bvuaddo" -> extendedDiffers("bvadd", a, b, "(_ zero_extend 1)");
		case "bvsaddo" -> extendedDiffers("bvadd", a, b, "(_ sign_extend 1)");
		case "bvusubo" -> "(bvult " + a + " " + b + ")";
		case "bvssubo" -> extendedDiffers("bvsub", a, b, "(_ sign_extend 1)");
		case "bvumulo" -> doubledDiffers(a, b, false);
		case "bvsmulo" -> doubledDiffers(a, b, true);
		default -> throw new AssertionError(predicate);
		};
		return replacement;
	}

	/** @return the string literal of {@code (_ char index)} */
	private static String charLiteral(final Object index) {
		if (!(index instanceof String) || !((String) index).matches("#x[0-9a-fA-F]{1,5}")) {
			throw new IllegalArgumentException("(_ char H) needs a hexadecimal H with 1 to 5 digits, not " + text(index));
		}
		final int codePoint = Integer.parseInt(((String) index).substring(2), 16);
		if (codePoint > MAX_CHAR) {
			throw new IllegalArgumentException("(_ char " + index + ") is above #x2ffff");
		}
		return "\"\\u{" + Integer.toHexString(codePoint) + "}\"";
	}

	/** {@code a} is the smallest signed number: its negation is itself and it is not 0. */
	private static String negOverflow(final String a) {
		return "(and (= (bvneg " + a + ") " + a + ") (not (= " + a + " (bvsub " + a + " " + a + "))))";
	}

	/** The operation in a width extended by one bit gives another result than in the width of the arguments. */
	private static String extendedDiffers(final String op, final String a, final String b, final String extend) {
		return "(not (= (" + extend + " (" + op + " " + a + " " + b + ")) (" + op + " (" + extend + " " + a + ") ("
				+ extend + " " + b + "))))";
	}

	/** The product in twice the width differs from the extended product in the width of the arguments. */
	private static String doubledDiffers(final String a, final String b, final boolean signed) {
		final String product = "(bvmul " + a + " " + b + ")";
		return "(not (= " + doubled(product, signed) + " (bvmul " + doubled(a, signed) + " " + doubled(b, signed)
				+ ")))";
	}

	/** {@code x} extended to twice its width, with sign or zeros. */
	private static String doubled(final String x, final boolean signed) {
		final String zeros = "(bvsub " + x + " " + x + ")";
		final String high =
				signed ? "(ite (bvslt " + x + " " + zeros + ") (bvnot " + zeros + ") " + zeros + ")" : zeros;
		return "(concat " + high + " " + x + ")";
	}

	private static String text(final Object tree) {
		final StringBuilder sb = new StringBuilder();
		print(tree, sb);
		return sb.toString();
	}

	private static void print(final Object tree, final StringBuilder sb) {
		if (tree instanceof String) {
			sb.append((String) tree);
			return;
		}
		sb.append('(');
		boolean first = true;
		for (final Object child : (List<?>) tree) {
			if (!first) {
				sb.append(' ');
			}
			first = false;
			print(child, sb);
		}
		sb.append(')');
	}

	private static Object parse(final List<String> tokens, final int[] position) {
		if (position[0] >= tokens.size()) {
			throw new IllegalArgumentException("Unexpected end of term");
		}
		final String token = tokens.get(position[0]++);
		if (")".equals(token)) {
			throw new IllegalArgumentException("Unexpected )");
		}
		if (!"(".equals(token)) {
			return token;
		}
		final List<Object> list = new ArrayList<>();
		while (position[0] < tokens.size() && !")".equals(tokens.get(position[0]))) {
			list.add(parse(tokens, position));
		}
		if (position[0] >= tokens.size()) {
			throw new IllegalArgumentException("Missing )");
		}
		position[0]++;
		return list;
	}

	/** Parentheses, quoted symbols, string literals and other atoms; comments are dropped. */
	private static List<String> tokenize(final String text) {
		final List<String> tokens = new ArrayList<>();
		int i = 0;
		while (i < text.length()) {
			final char c = text.charAt(i);
			if (Character.isWhitespace(c)) {
				i++;
			} else if (c == ';') {
				while (i < text.length() && text.charAt(i) != '\n') {
					i++;
				}
			} else if (c == '(' || c == ')') {
				tokens.add(String.valueOf(c));
				i++;
			} else if (c == '|') {
				final int end = text.indexOf('|', i + 1);
				if (end < 0) {
					throw new IllegalArgumentException("Unterminated quoted symbol");
				}
				tokens.add(text.substring(i, end + 1));
				i = end + 1;
			} else if (c == '"') {
				int end = i + 1;
				while (true) {
					end = text.indexOf('"', end);
					if (end < 0) {
						throw new IllegalArgumentException("Unterminated string literal");
					}
					if (end + 1 < text.length() && text.charAt(end + 1) == '"') {
						end += 2;
					} else {
						break;
					}
				}
				tokens.add(text.substring(i, end + 1));
				i = end + 1;
			} else {
				int end = i;
				while (end < text.length() && !Character.isWhitespace(text.charAt(end))
						&& "()|\";".indexOf(text.charAt(end)) < 0) {
					end++;
				}
				tokens.add(text.substring(i, end));
				i = end;
			}
		}
		return tokens;
	}
}
