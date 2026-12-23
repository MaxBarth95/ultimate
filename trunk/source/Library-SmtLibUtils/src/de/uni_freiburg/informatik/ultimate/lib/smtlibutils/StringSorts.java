/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE SmtLibUtils Library.
 *
 * The ULTIMATE SmtLibUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SmtLibUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SmtLibUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SmtLibUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SmtLibUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils;

import java.util.ArrayDeque;
import java.util.HashSet;
import java.util.Optional;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.logic.AnnotatedTerm;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.DataType;
import de.uni_freiburg.informatik.ultimate.logic.LambdaTerm;
import de.uni_freiburg.informatik.ultimate.logic.LetTerm;
import de.uni_freiburg.informatik.ultimate.logic.MatchTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Uses of the SMT-LIB theory of strings, i.e., of the sorts {@code String} and {@code RegLan}, in sorts and terms,
 * also where they are nested: as argument of a sort such as an array, in a field of a datatype, in the sort of a
 * function symbol or of a bound variable.
 * <p>
 * Unlike {@link TermClassifier#getOccuringSortNames()}, which records the sort of each subterm only, this also finds
 * strings in {@code (= a b)} where {@code a} and {@code b} are arrays of strings.
 */
public final class StringSorts {

	/**
	 * A use of the theory of strings: a subterm, and the sort through which it uses strings (its own sort, the sort of
	 * a parameter of its function symbol, or the sort of a variable it binds).
	 */
	public record Use(Term term, Sort sort) {
	}

	private StringSorts() {
		// static methods only
	}

	/**
	 * @return whether the sort is {@code String} or {@code RegLan}, or contains one of them as argument, also in a
	 *         field of a datatype
	 */
	public static boolean containsStringSort(final Sort sort) {
		final ArrayDeque<Sort> todo = new ArrayDeque<>();
		final Set<Sort> seen = new HashSet<>();
		todo.push(sort);
		while (!todo.isEmpty()) {
			final Sort current = todo.pop().getRealSort();
			if (!seen.add(current)) {
				continue;
			}
			if (SmtSortUtils.isStringSort(current) || SmtSortUtils.isRegLanSort(current)) {
				return true;
			}
			for (final Sort argument : current.getArguments()) {
				todo.push(argument);
			}
			if (current.getSortSymbol() instanceof DataType) {
				final DataType.Constructor[] constructors = ((DataType) current.getSortSymbol()).getConstructors();
				if (constructors == null) {
					throw new IllegalStateException("Datatype without constructors: " + current);
				}
				for (final DataType.Constructor constructor : constructors) {
					for (final Sort field : constructor.getArgumentSorts()) {
						todo.push(field);
					}
				}
			}
		}
		return false;
	}

	/**
	 * @return the first use of the theory of strings found in the term, if there is one
	 * @throws UnsupportedOperationException
	 *             for a kind of term this method does not know
	 */
	public static Optional<Use> findUse(final Term term) {
		final ArrayDeque<Term> todo = new ArrayDeque<>();
		final Set<Term> seen = new HashSet<>();
		todo.push(term);
		while (!todo.isEmpty()) {
			final Term current = todo.pop();
			if (!seen.add(current)) {
				continue;
			}
			if (containsStringSort(current.getSort())) {
				return Optional.of(new Use(current, current.getSort()));
			}
			if (current instanceof ApplicationTerm) {
				final ApplicationTerm app = (ApplicationTerm) current;
				for (final Sort sort : app.getFunction().getParameterSorts()) {
					if (containsStringSort(sort)) {
						return Optional.of(new Use(current, sort));
					}
				}
				for (final Term param : app.getParameters()) {
					todo.push(param);
				}
			} else if (current instanceof AnnotatedTerm) {
				todo.push(((AnnotatedTerm) current).getSubterm());
			} else if (current instanceof LetTerm) {
				final LetTerm let = (LetTerm) current;
				for (final TermVariable var : let.getVariables()) {
					todo.push(var);
				}
				for (final Term value : let.getValues()) {
					todo.push(value);
				}
				todo.push(let.getSubTerm());
			} else if (current instanceof QuantifiedFormula) {
				final QuantifiedFormula quantified = (QuantifiedFormula) current;
				for (final TermVariable var : quantified.getVariables()) {
					todo.push(var);
				}
				todo.push(quantified.getSubformula());
			} else if (current instanceof LambdaTerm) {
				final LambdaTerm lambda = (LambdaTerm) current;
				for (final TermVariable var : lambda.getVariables()) {
					todo.push(var);
				}
				todo.push(lambda.getSubterm());
			} else if (current instanceof MatchTerm) {
				final MatchTerm match = (MatchTerm) current;
				todo.push(match.getDataTerm());
				for (final TermVariable[] vars : match.getVariables()) {
					for (final TermVariable var : vars) {
						todo.push(var);
					}
				}
				for (final Term matchCase : match.getCases()) {
					todo.push(matchCase);
				}
			} else if (!(current instanceof ConstantTerm) && !(current instanceof TermVariable)) {
				throw new UnsupportedOperationException("Unknown kind of term: " + current.getClass());
			}
		}
		return Optional.empty();
	}
}
