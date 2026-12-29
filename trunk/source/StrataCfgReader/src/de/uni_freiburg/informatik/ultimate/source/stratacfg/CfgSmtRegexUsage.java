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

import java.util.List;
import java.util.Set;

import com.google.gson.JsonElement;
import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;

/**
 * Whether a {@code cfg-smt} file uses regular expressions, and whether it mentions the sort {@code RegLan}, decided on
 * the JSON before the script of the ICFG exists, since that decides the solver of the script.
 *
 * Only the SMT-LIB text of the file is read: the declarations, the sorts of the variables, the axioms, and the
 * {@code assume} and assigned {@code term} of the edges; labels, names and reasons are free text. The text is split
 * into SMT-LIB symbols (string literals and comments are skipped; a quoted symbol {@code |re.*|} counts as
 * {@code re.*}). The file uses regular expressions if a symbol is the sort {@code RegLan} or a function of the theory
 * of strings on regular expressions. The sort {@code RegLan} is only written where a symbol or bound variable gets
 * that sort (a declaration, a variable or a binder), so a file that mentions it is taken to have a symbol of that sort.
 * This errs only towards "has a symbol", which keeps the normal solver. In the same pass it finds out whether the file
 * has a quantifier.
 *
 * Parts of the file that do not have the shape of the format are skipped here: the reader rejects them right after,
 * with a message that names them.
 */
public final class CfgSmtRegexUsage {

	/** The functions of the SMT-LIB theory of strings that take or give a regular expression. */
	private static final Set<String> REGEX_FUNCTIONS = Set.of("str.in_re", "str.to_re", "re.none", "re.all",
			"re.allchar", "re.++", "re.union", "re.inter", "re.*", "re.+", "re.opt", "re.range", "re.comp", "re.diff",
			"re.loop", "re.^");

	private final boolean mUsesRegularExpressions;
	private final boolean mMentionsRegLan;
	private final boolean mUsesQuantifiers;

	private CfgSmtRegexUsage(final boolean usesRegularExpressions, final boolean mentionsRegLan,
			final boolean usesQuantifiers) {
		mUsesRegularExpressions = usesRegularExpressions;
		mMentionsRegLan = mentionsRegLan;
		mUsesQuantifiers = usesQuantifiers;
	}

	public static CfgSmtRegexUsage of(final JsonObject root) {
		final boolean[] found = new boolean[3];
		for (final JsonElement declaration : array(root, "declarations")) {
			scanString(declaration, found);
		}
		for (final JsonElement graph : array(root, "graphs")) {
			if (!graph.isJsonObject()) {
				continue;
			}
			final JsonObject g = graph.getAsJsonObject();
			for (final JsonElement variable : array(g, "variables")) {
				if (variable.isJsonObject()) {
					scanString(variable.getAsJsonObject().get("sort"), found);
				}
			}
			for (final JsonElement axiom : array(g, "axioms")) {
				scanString(axiom, found);
			}
			for (final JsonElement edge : array(g, "edges")) {
				if (!edge.isJsonObject()) {
					continue;
				}
				final JsonObject e = edge.getAsJsonObject();
				scanString(e.get("assume"), found);
				final JsonElement assign = e.get("assign");
				if (assign != null && assign.isJsonObject()) {
					scanString(assign.getAsJsonObject().get("term"), found);
				}
			}
		}
		return new CfgSmtRegexUsage(found[0], found[1], found[2]);
	}

	public boolean usesRegularExpressions() {
		return mUsesRegularExpressions;
	}

	/** @return whether the file mentions the sort {@code RegLan}, i.e., may have a symbol of that sort */
	public boolean mentionsRegLan() {
		return mMentionsRegLan;
	}

	/** @return whether a declaration, an axiom or an edge has a quantifier */
	public boolean usesQuantifiers() {
		return mUsesQuantifiers;
	}

	/** The elements of the array {@code field} of {@code object}, or none if it is no array. */
	private static Iterable<JsonElement> array(final JsonObject object, final String field) {
		final JsonElement element = object.get(field);
		return element != null && element.isJsonArray() ? element.getAsJsonArray() : List.of();
	}

	private static void scanString(final JsonElement element, final boolean[] found) {
		if (element != null && element.isJsonPrimitive() && element.getAsJsonPrimitive().isString()) {
			scan(element.getAsString(), found);
		}
	}

	/** Splits {@code text} into SMT-LIB symbols and records what they show. */
	private static void scan(final String text, final boolean[] found) {
		int i = 0;
		while (i < text.length()) {
			final char c = text.charAt(i);
			if (c == '"') {
				// string literal; "" is a quote inside it
				i++;
				while (i < text.length()) {
					if (text.charAt(i) == '"') {
						if (i + 1 < text.length() && text.charAt(i + 1) == '"') {
							i += 2;
							continue;
						}
						break;
					}
					i++;
				}
				i++;
			} else if (c == ';') {
				final int end = text.indexOf('\n', i);
				i = end < 0 ? text.length() : end + 1;
			} else if (c == '|') {
				final int end = text.indexOf('|', i + 1);
				final int stop = end < 0 ? text.length() : end;
				record(text.substring(i + 1, stop), found);
				i = stop + 1;
			} else if (c == '(' || c == ')' || Character.isWhitespace(c)) {
				i++;
			} else {
				int end = i;
				while (end < text.length() && !isDelimiter(text.charAt(end))) {
					end++;
				}
				record(text.substring(i, end), found);
				i = end;
			}
		}
	}

	private static boolean isDelimiter(final char c) {
		return c == '(' || c == ')' || c == '"' || c == '|' || c == ';' || Character.isWhitespace(c);
	}

	private static void record(final String symbol, final boolean[] found) {
		if (SmtSortUtils.REGLAN_SORT.equals(symbol)) {
			found[0] = true;
			found[1] = true;
		} else if (REGEX_FUNCTIONS.contains(symbol)) {
			found[0] = true;
		} else if ("forall".equals(symbol) || "exists".equals(symbol)) {
			found[2] = true;
		}
	}

	@Override
	public String toString() {
		return "regular expressions " + mUsesRegularExpressions + ", RegLan mentioned " + mMentionsRegLan + ", quantifiers "
				+ mUsesQuantifiers;
	}
}
