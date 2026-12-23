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

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.DeclarationInformation.StorageClass;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;

/**
 * Shows the bound variables of a quantifier in a trace by their Strata names. strataToBoogie names a bound variable
 * {@code x$qN}, where N is its de Bruijn depth, because Strata's own terms are nameless (see its README,
 * "Identifiers"). The suffix is dropped for a bound variable only if no other identifier of the quantifier, free or
 * bound, has the resulting name; otherwise its Boogie name stays. So the shown formula never captures a variable,
 * e.g. {@code forall x$q0 :: exists x$q1 :: x$q0 < x$q1} stays as it is.
 *
 * Apply it to an outermost quantifier only, after free identifiers have their Strata names: identifiers outside the
 * quantifier cannot be captured by its binders.
 */
final class StrataBoundNames {

	private static final Pattern BOUND_NAME = Pattern.compile("^(.+)\\$q[0-9]+$");

	private StrataBoundNames() {
		// utility class
	}

	/**
	 * @return {@code quant} with each bound variable {@code b$qN} renamed to its Strata name where that is unambiguous,
	 *         or {@code quant} itself if no variable is renamed
	 */
	static Expression restore(final QuantifierExpression quant) {
		final Collector names = new Collector();
		names.processExpression(quant);
		final Map<String, Integer> candidates = new HashMap<>();
		for (final String b : names.mBound) {
			final String c = strataName(b);
			if (c != null) {
				candidates.merge(c, 1, Integer::sum);
			}
		}
		final Map<String, String> renaming = new HashMap<>();
		for (final String b : names.mBound) {
			final String c = strataName(b);
			if (c != null && candidates.get(c) == 1 && !names.mOther.contains(c) && !names.mBound.contains(c)) {
				renaming.put(b, c);
			}
		}
		if (renaming.isEmpty()) {
			return quant;
		}
		return new BoundRenamer(renaming).processExpression(quant);
	}

	/**
	 * @return the Strata name of a bound variable {@code b$qN}, or null if the name has no such suffix
	 */
	private static String strataName(final String boogieName) {
		final Matcher m = BOUND_NAME.matcher(boogieName);
		return m.matches() ? StrataNames.decode(m.group(1)) : null;
	}

	private static boolean isBound(final IdentifierExpression id) {
		return id.getDeclarationInformation() != null
				&& id.getDeclarationInformation().getStorageClass() == StorageClass.QUANTIFIED;
	}

	/**
	 * Collects the names bound by the quantifiers of a subtree, and the names of all other identifiers and functions
	 * in it.
	 */
	private static final class Collector extends BoogieTransformer {
		private final Set<String> mBound = new HashSet<>();
		private final Set<String> mOther = new HashSet<>();

		@Override
		protected Expression processExpression(final Expression expr) {
			if (expr instanceof final QuantifierExpression quant) {
				for (final VarList vl : quant.getParameters()) {
					for (final String id : vl.getIdentifiers()) {
						mBound.add(id);
					}
				}
			} else if (expr instanceof final IdentifierExpression id && !isBound(id)) {
				mOther.add(id.getIdentifier());
			} else if (expr instanceof final FunctionApplication app) {
				mOther.add(app.getIdentifier());
			}
			return super.processExpression(expr);
		}
	}

	/**
	 * Renames bound variables, in the binders and where they are used.
	 */
	private static final class BoundRenamer extends BoogieTransformer {
		private final Map<String, String> mRenaming;

		private BoundRenamer(final Map<String, String> renaming) {
			mRenaming = renaming;
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			if (expr instanceof final IdentifierExpression id && isBound(id)) {
				final String name = mRenaming.get(id.getIdentifier());
				if (name == null) {
					return id;
				}
				final IdentifierExpression rtr =
						new IdentifierExpression(id.getLocation(), id.getType(), name, id.getDeclarationInformation());
				ModelUtils.copyAnnotations(id, rtr);
				return rtr;
			}
			return super.processExpression(expr);
		}

		@Override
		protected VarList processVarList(final VarList vl) {
			final VarList processed = super.processVarList(vl);
			final String[] ids = processed.getIdentifiers();
			final String[] newIds = new String[ids.length];
			boolean changed = false;
			for (int i = 0; i < ids.length; i++) {
				newIds[i] = mRenaming.getOrDefault(ids[i], ids[i]);
				changed |= !newIds[i].equals(ids[i]);
			}
			if (!changed) {
				return processed;
			}
			final VarList rtr =
					new VarList(processed.getLocation(), newIds, processed.getType(), processed.getWhereClause());
			ModelUtils.copyAnnotations(processed, rtr);
			return rtr;
		}
	}
}
