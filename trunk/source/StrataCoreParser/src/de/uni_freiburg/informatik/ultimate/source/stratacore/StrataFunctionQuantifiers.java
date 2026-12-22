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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieAstCopier;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Trigger;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogiePrettyPrinter;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;

/**
 * Eliminates quantified variables of a function type that are only applied
 * (docs/strata-frontend/rec-function-params.md).
 *
 * {@link StrataSupportChecker} rejects every quantifier over a type that contains a function type (LAMBDAS.md, section
 * 5.3): a solver's model may contain only some of the functions. Strata writes such a quantifier in the termination
 * lemma of every {@code rec} function with a function-typed parameter, for example Strata-Python's prelude function
 * {@code List_filter(l : ListAny, f : Any -> bool)}:
 *
 * <pre>
 * forall l : ListAny :: facts(l) ==> forall f : arrow Any bool :: hyps ==> ($apply(f, head(l)) ==> C(l))
 * </pre>
 *
 * Here {@code f} is only applied, to arguments that do not depend on variables bound inside its quantifier. Such a
 * variable is replaced by one variable per distinct argument (Ackermann's reduction):
 *
 * <pre>
 * forall f : A -> B :: P[f(t_1), ..., f(t_n)]   becomes   forall b_1, ..., b_n : B :: C ==> P[b_1, ..., b_n]
 * exists f : A -> B :: P[f(t_1), ..., f(t_n)]   becomes   exists b_1, ..., b_n : B :: C && P[b_1, ..., b_n]
 * </pre>
 *
 * with {@code C} the conjunction of {@code t_i == t_j ==> b_i == b_j} for {@code i < j}. With {@code n = 0} the
 * variable is simply removed. This is an equivalence in Strata's semantics, where a function type denotes all total
 * functions (LAMBDAS.md, section 4): an {@code f} gives the values {@code b_i = f(t_i)}, which satisfy {@code C};
 * values that satisfy {@code C} are those of the function that maps each {@code t_i} to {@code b_i} and every other
 * argument to a fixed value of {@code B} (types are not empty). Afterwards no quantifier ranges over the function
 * type, so the checker's concern does not arise.
 *
 * Only where it is exact and needs no datatype facts:
 * <ul>
 * <li>{@code f} has the type {@code arrow A B} itself (not a map of functions or a datatype with function fields);</li>
 * <li>every occurrence of {@code f} in the quantifier's body is the function of an {@code $apply} whose argument
 * mentions neither {@code f} nor a variable bound inside the quantifier;</li>
 * <li>if {@code f} is applied, {@code B} is {@code bool}, {@code int}, {@code real} or a bitvector type, so that the
 * new variables need no datatype facts; if it is applied to two or more distinct arguments, so is {@code A}, so that
 * {@code C} compares values that need no facts either.</li>
 * </ul>
 * Every other quantifier is left as it is, and the checker judges it as before. The definitions of lambdas (read by
 * {@link StrataLambdaEncoder} in their form) and of {@code rec} functions (dropped by the checker) are left as they
 * are, and so are the exporter's declarations of Strata's own types and operators.
 */
public final class StrataFunctionQuantifiers {

	private static final String APP_SUFFIX = "$app";

	/** The unit with the variables eliminated, and how many were eliminated. */
	public record Result(Unit unit, int eliminatedVariables) {
	}

	private final String mArrow;
	private final String mApply;
	/** Every identifier of the unit, and the fresh variables made so far. */
	private final Set<String> mNames = new HashSet<>();
	private int mEliminated;

	private StrataFunctionQuantifiers(final String arrow, final String apply) {
		mArrow = arrow;
		mApply = apply;
	}

	/**
	 * As {@link #eliminate(Unit)}, and logs how many variables were eliminated.
	 */
	public static Unit eliminate(final Unit unit, final ILogger logger) {
		final Result result = eliminate(unit);
		if (result.eliminatedVariables() > 0) {
			logger.info("Eliminated " + result.eliminatedVariables()
					+ " quantified variables of function types that are only applied or not used");
		}
		return result.unit();
	}

	/**
	 * @return {@code unit} with every quantified variable of a function type that is only applied eliminated, where
	 *         that is exact; the same object if there is none
	 */
	public static Result eliminate(final Unit unit) {
		String arrow = null;
		String apply = null;
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final TypeDeclaration td && StrataSupportChecker.ARROW
					.equals(StrataSupportChecker.attributeString(td.getAttributes(), StrataSupportChecker.ATTR_TYPE))) {
				arrow = td.getIdentifier();
			} else if (d instanceof final FunctionDeclaration f
					&& StrataSupportChecker.hasAttribute(f.getAttributes(), StrataSupportChecker.ATTR_APPLY)) {
				apply = f.getIdentifier();
			}
		}
		if (arrow == null) {
			return new Result(unit, 0);
		}
		// Without a declaration of $apply (pruned when nothing applies a function value), variables can only be
		// removed, not replaced.
		return new StrataFunctionQuantifiers(arrow, apply).run(unit);
	}

	private Result run(final Unit unit) {
		unit.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final IdentifierExpression id) {
				mNames.add(id.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final VarList vl) {
				mNames.addAll(Arrays.asList(vl.getIdentifiers()));
				return true;
			}
		});
		final Eliminator eliminator = new Eliminator();
		final Declaration[] decls = unit.getDeclarations();
		final Declaration[] result = new Declaration[decls.length];
		boolean changed = false;
		for (int i = 0; i < decls.length; i++) {
			result[i] = skipped(decls[i]) ? decls[i] : eliminator.declaration(decls[i]);
			changed |= result[i] != decls[i];
		}
		if (!changed) {
			return new Result(unit, 0);
		}
		final Unit eliminated = new Unit(unit.getLocation(), result);
		ModelUtils.copyAnnotations(unit, eliminated);
		return new Result(eliminated, mEliminated);
	}

	/**
	 * The declarations left as they are: Strata's own types and operators, {@code arrow} and {@code $apply}, and the
	 * definitions of lambdas and {@code rec} functions.
	 */
	private static boolean skipped(final Declaration d) {
		final Attribute[] attrs = d.getAttributes();
		return StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_TYPE)
				|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_OP)
				|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_APPLY)
				|| d instanceof Axiom && (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_LAMBDA_DEF)
						|| StrataSupportChecker.attributeString(attrs, StrataSupportChecker.ATTR_REC_DEF) != null);
	}

	private final class Eliminator extends BoogieTransformer {

		Declaration declaration(final Declaration d) {
			return processDeclaration(d);
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			final Expression e = super.processExpression(expr);
			if (e instanceof final QuantifierExpression q && q.getTypeParams().length == 0) {
				return eliminateIn(q);
			}
			return e;
		}
	}

	/** {@code q} with each of its function-typed variables that can be eliminated eliminated. */
	private Expression eliminateIn(final QuantifierExpression q) {
		final List<VarList> params = new ArrayList<>();
		Expression body = q.getSubformula();
		boolean changed = false;
		for (final VarList vl : q.getParameters()) {
			final List<String> kept = new ArrayList<>();
			for (final String x : vl.getIdentifiers()) {
				final Elimination el = vl.getWhereClause() == null ? eliminate(x, vl.getType(), body, q) : null;
				if (el == null) {
					kept.add(x);
					continue;
				}
				changed = true;
				mEliminated++;
				body = el.body();
				params.addAll(el.params());
			}
			if (kept.size() == vl.getIdentifiers().length) {
				params.add(vl);
			} else if (!kept.isEmpty()) {
				final VarList rest = new VarList(vl.getLocation(), kept.toArray(new String[kept.size()]), vl.getType());
				ModelUtils.copyAnnotations(vl, rest);
				params.add(rest);
			}
		}
		if (!changed) {
			return q;
		}
		if (params.isEmpty()) {
			return body;
		}
		// The triggers mention the eliminated variables or are no longer valid patterns; they do not change the
		// meaning.
		final Attribute[] attrs = q.getAttributes() == null ? new Attribute[0]
				: Arrays.stream(q.getAttributes()).filter(a -> !(a instanceof Trigger)).toArray(Attribute[]::new);
		final QuantifierExpression result = new QuantifierExpression(q.getLocation(), q.isUniversal(), new String[0],
				params.toArray(new VarList[params.size()]), attrs, body);
		ModelUtils.copyAnnotations(q, result);
		return result;
	}

	/** The new variables and body after eliminating {@code x}. */
	private record Elimination(List<VarList> params, Expression body) {
	}

	/**
	 * @return the elimination of the variable {@code x} of type {@code type} bound by {@code q} in {@code body}, or
	 *         null if it is not exact
	 */
	private Elimination eliminate(final String x, final ASTType type, final Expression body,
			final QuantifierExpression q) {
		if (!(type instanceof final NamedType nt) || !nt.getName().equals(mArrow) || nt.getTypeArgs() == null
				|| nt.getTypeArgs().length != 2) {
			return null;
		}
		final ASTType argType = nt.getTypeArgs()[0];
		final ASTType resultType = nt.getTypeArgs()[1];
		final Replacer replacer = new Replacer(x, q.getLocation());
		final Expression replaced = replacer.replace(body);
		if (replacer.mFailed || mentionsFree(replaced, x)) {
			return null;
		}
		final List<Expression> args = new ArrayList<>(replacer.mArgs.values());
		final List<String> vars = replacer.mVars;
		if (!args.isEmpty() && !(resultType instanceof PrimitiveType)
				|| args.size() > 1 && !(argType instanceof PrimitiveType)) {
			return null;
		}
		final ILocation loc = q.getLocation();
		final List<VarList> params = new ArrayList<>();
		for (final String b : vars) {
			params.add(new VarList(loc, new String[] { b }, copy(resultType)));
		}
		Expression consistency = null;
		for (int i = 0; i < args.size(); i++) {
			for (int j = i + 1; j < args.size(); j++) {
				final Expression c = new BinaryExpression(loc, BinaryExpression.Operator.LOGICIMPLIES,
						new BinaryExpression(loc, BinaryExpression.Operator.COMPEQ, copy(args.get(i)),
								copy(args.get(j))),
						new BinaryExpression(loc, BinaryExpression.Operator.COMPEQ,
								new IdentifierExpression(loc, vars.get(i)),
								new IdentifierExpression(loc, vars.get(j))));
				consistency = consistency == null ? c
						: new BinaryExpression(loc, BinaryExpression.Operator.LOGICAND, consistency, c);
			}
		}
		final Expression newBody = consistency == null ? replaced
				: new BinaryExpression(loc,
						q.isUniversal() ? BinaryExpression.Operator.LOGICIMPLIES : BinaryExpression.Operator.LOGICAND,
						consistency, replaced);
		return new Elimination(params, newBody);
	}

	/**
	 * Replaces each {@code $apply(x, t)} by the variable for {@code t}, and fails if {@code t} mentions {@code x} or a
	 * variable bound inside the quantifier of {@code x}. Stops at a quantifier that binds {@code x} again.
	 */
	private final class Replacer extends BoogieTransformer {
		private final String mVar;
		private final ILocation mLoc;
		/** The distinct arguments, by their text, and the variable of each, in order. */
		private final Map<String, Expression> mArgs = new LinkedHashMap<>();
		private final List<String> mVars = new ArrayList<>();
		private final Deque<Set<String>> mInnerBound = new ArrayDeque<>();
		private boolean mFailed;

		Replacer(final String var, final ILocation loc) {
			mVar = var;
			mLoc = loc;
		}

		Expression replace(final Expression e) {
			return processExpression(e);
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			if (expr instanceof final QuantifierExpression q) {
				final Set<String> bound = new HashSet<>();
				for (final VarList vl : q.getParameters()) {
					bound.addAll(Arrays.asList(vl.getIdentifiers()));
				}
				if (bound.contains(mVar)) {
					// x is bound again here: its occurrences inside are another variable.
					return expr;
				}
				mInnerBound.push(bound);
				try {
					return super.processExpression(expr);
				} finally {
					mInnerBound.pop();
				}
			}
			if (expr instanceof final FunctionApplication app && mApply != null && app.getIdentifier().equals(mApply)
					&& app.getArguments().length == 2 && app.getArguments()[0] instanceof final IdentifierExpression f
					&& f.getIdentifier().equals(mVar)) {
				final Expression arg = app.getArguments()[1];
				if (mentionsFree(arg, mVar) || mentionsAny(arg, mInnerBound)) {
					mFailed = true;
					return expr;
				}
				final String key = BoogiePrettyPrinter.print(arg);
				if (!mArgs.containsKey(key)) {
					mArgs.put(key, arg);
					mVars.add(fresh(mVar));
				}
				return new IdentifierExpression(mLoc, mVars.get(new ArrayList<>(mArgs.keySet()).indexOf(key)));
			}
			return super.processExpression(expr);
		}
	}

	/** Whether {@code e} mentions the variable {@code x} where it is not bound again. */
	private static boolean mentionsFree(final Expression e, final String x) {
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				return Arrays.stream(q.getParameters()).noneMatch(vl -> Arrays.asList(vl.getIdentifiers()).contains(x));
			}

			@Override
			public boolean visit(final IdentifierExpression id) {
				if (id.getIdentifier().equals(x)) {
					found[0] = true;
				}
				return true;
			}
		});
		return found[0];
	}

	/** Whether {@code e} mentions a variable of one of {@code bound}. */
	private static boolean mentionsAny(final Expression e, final Iterable<Set<String>> bound) {
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final IdentifierExpression id) {
				for (final Set<String> s : bound) {
					if (s.contains(id.getIdentifier())) {
						found[0] = true;
					}
				}
				return true;
			}
		});
		return found[0];
	}

	private String fresh(final String x) {
		String name = x + APP_SUFFIX;
		int n = 0;
		while (mNames.contains(name)) {
			name = x + APP_SUFFIX + n++;
		}
		mNames.add(name);
		return name;
	}

	private static Expression copy(final Expression e) {
		return new BoogieAstCopier() {
			Expression apply(final Expression x) {
				return processExpression(x);
			}
		}.apply(e);
	}

	private static ASTType copy(final ASTType t) {
		return new BoogieAstCopier() {
			ASTType apply(final ASTType x) {
				return processType(x);
			}
		}.apply(t);
	}
}
