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
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieAstCopier;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieSubstitution;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayAccessExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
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
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Trigger;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;

/**
 * Turns the exporter's encoding of function-typed values and lambdas into Boogie that Ultimate translates, with the
 * meaning Strata gives them (docs/strata-frontend/LAMBDAS.md).
 *
 * The exporter writes Strata's function type {@code A -> B} as the marked type {@code arrow A B}, the application of a
 * function-typed value as {@code $apply(f, a)}, and each lambda lifted to a function {@code $lambdaK} of what it
 * captures, defined by a marked axiom {@code forall k̄, x :: $apply($lambdaK(k̄), x) == e}. This class
 * <ol>
 * <li>makes every {@code arrow A B} the map type {@code [A]B}, which Ultimate translates to the SMT sort
 * {@code (Array A B)}: total and extensional, as Strata's own SMT encoding of function types;</li>
 * <li>makes every {@code $apply(f, a)} the map select {@code f[a]};</li>
 * <li>beta-reduces: {@code $lambdaK(t̄)[a]} becomes {@code e[k̄ := t̄, x := a]}, an instance of the definition. To make
 * such redexes visible, it first inlines every application of a function with a body whose signature contains a
 * function type, as Ultimate's FunctionInliner would do later anyway;</li>
 * <li>drops each lifted lambda that nothing refers to any more, with its definition, and the declarations of
 * {@code arrow} and {@code $apply};</li>
 * <li>writes each remaining definition with Strata's trigger:
 * {@code forall k̄, x :: {$lambdaK(k̄)[x]} $lambdaK(k̄)[x] == e}.</li>
 * </ol>
 * The reduction terminates without a bound: the types are simple (polymorphism is rejected before), so the lambda
 * terms are strongly normalizing, and the inlined function bodies are not recursive. A cycle among definitions or
 * function bodies, which the exporter never writes, throws.
 *
 * It runs after {@link StrataSupportChecker} has accepted the unit, and before the locations are relocated: nodes
 * it builds carry the Boogie location of the node they replace, and copied bodies the location of their definition.
 */
public final class StrataLambdaEncoder {

	private static final String APPLY = "$apply";

	/**
	 * The definition of a lifted lambda: {@code forall k̄, x :: $apply(lambda(k̄), x) == body}.
	 *
	 * @param lambda
	 *            the lifted function
	 * @param typeParams
	 *            the type parameters of the quantifier
	 * @param captures
	 *            the bound variables {@code k̄}, in the order of the lifted function's parameters
	 * @param argument
	 *            the bound variable {@code x}, the lambda's argument
	 * @param parameters
	 *            the quantifier's variables, one per {@code VarList}: the captures, then the argument
	 * @param body
	 *            the lambda's body
	 * @param axiom
	 *            the definition as the exporter wrote it
	 */
	public record LambdaDefinition(String lambda, String[] typeParams, List<String> captures, String argument,
			List<VarList> parameters, Expression body, Axiom axiom) {

		/**
		 * Reads the definition {@code ax}, which the exporter marked {@code strata_lambda_def}.
		 *
		 * @throws StrataExporterException
		 *             if it does not have the exporter's form
		 */
		public static LambdaDefinition of(final Axiom ax) {
			final String lambda = StrataSupportChecker.attributeString(ax.getAttributes(),
					StrataSupportChecker.ATTR_LAMBDA_DEF);
			if (lambda == null || lambda.isEmpty()) {
				throw malformed(ax, "it names no lambda");
			}
			if (!(ax.getFormula() instanceof final QuantifierExpression q) || !q.isUniversal()) {
				throw malformed(ax, "it is not a universal quantifier");
			}
			final List<VarList> parameters = new ArrayList<>();
			final List<String> bound = new ArrayList<>();
			for (final VarList vl : q.getParameters()) {
				for (final String id : vl.getIdentifiers()) {
					parameters.add(new VarList(vl.getLocation(), new String[] { id }, vl.getType()));
					bound.add(id);
				}
			}
			if (bound.isEmpty()) {
				throw malformed(ax, "it binds no variable");
			}
			if (!(q.getSubformula() instanceof final BinaryExpression eq)
					|| eq.getOperator() != BinaryExpression.Operator.COMPEQ
					|| !(eq.getLeft() instanceof final FunctionApplication apply)
					|| !APPLY.equals(apply.getIdentifier()) || apply.getArguments().length != 2
					|| !(apply.getArguments()[0] instanceof final FunctionApplication head)
					|| !lambda.equals(head.getIdentifier())
					|| !(apply.getArguments()[1] instanceof final IdentifierExpression arg)) {
				throw malformed(ax, "it is not `$apply(" + lambda + "(...), x) == body`");
			}
			final List<String> captures = bound.subList(0, bound.size() - 1);
			final String argument = bound.get(bound.size() - 1);
			final Expression[] headArgs = head.getArguments();
			if (headArgs.length != captures.size() || !argument.equals(arg.getIdentifier())) {
				throw malformed(ax, "its bound variables are not the lambda's captures and argument");
			}
			for (int i = 0; i < headArgs.length; i++) {
				if (!(headArgs[i] instanceof final IdentifierExpression id)
						|| !captures.get(i).equals(id.getIdentifier())) {
					throw malformed(ax, "its bound variables are not the lambda's captures and argument");
				}
			}
			return new LambdaDefinition(lambda, q.getTypeParams(), List.copyOf(captures), argument,
					List.copyOf(parameters), eq.getRight(), ax);
		}

		private static StrataExporterException malformed(final Axiom ax, final String why) {
			return new StrataExporterException("The definition of a lambda written by the Strata to Boogie exporter "
					+ "(line " + ax.getLocation().getStartLine() + ") does not have the expected form: " + why);
		}
	}

	private final String mArrow;
	private final Map<String, LambdaDefinition> mDefinitions;
	private final Map<String, FunctionDeclaration> mInlined;
	private final Rewriter mRewriter = new Rewriter();
	/** The bodies of definitions and inlined functions after rewriting; null while one is being rewritten. */
	private final Map<String, Expression> mLambdaBodies = new HashMap<>();
	private final Map<String, Expression> mFunctionBodies = new HashMap<>();

	private StrataLambdaEncoder(final String arrow, final Map<String, LambdaDefinition> definitions,
			final Map<String, FunctionDeclaration> inlined) {
		mArrow = arrow;
		mDefinitions = definitions;
		mInlined = inlined;
	}

	/**
	 * The unit with function types, applications and lambdas in the form described in the class comment; the same
	 * object if it has no function type.
	 *
	 * @throws StrataExporterException
	 *             if the exporter's encoding does not have the expected form
	 */
	public static Unit encode(final Unit unit) {
		String arrow = null;
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final TypeDeclaration td && StrataSupportChecker.ARROW.equals(
					StrataSupportChecker.attributeString(td.getAttributes(), StrataSupportChecker.ATTR_TYPE))) {
				arrow = td.getIdentifier();
			}
		}
		if (arrow == null) {
			return unit;
		}
		final Map<String, LambdaDefinition> definitions = new LinkedHashMap<>();
		final Set<String> lambdas = new HashSet<>();
		final Map<String, FunctionDeclaration> inlined = new HashMap<>();
		for (final Declaration d : unit.getDeclarations()) {
			final Attribute[] attrs = d.getAttributes();
			if (d instanceof final Axiom ax
					&& StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_LAMBDA_DEF)) {
				final LambdaDefinition def = LambdaDefinition.of(ax);
				if (definitions.put(def.lambda(), def) != null) {
					throw new StrataExporterException("Two definitions of the lambda " + def.lambda());
				}
			} else if (d instanceof final FunctionDeclaration f) {
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_LAMBDA)) {
					lambdas.add(f.getIdentifier());
				} else if (f.getBody() != null && f.getTypeParams().length == 0 && mentionsArrow(f, arrow)) {
					inlined.put(f.getIdentifier(), f);
				}
			}
		}
		if (!lambdas.equals(definitions.keySet())) {
			throw new StrataExporterException("The lambdas declared by the Strata to Boogie exporter " + lambdas
					+ " are not the ones it defines " + definitions.keySet());
		}
		return new StrataLambdaEncoder(arrow, definitions, inlined).run(unit);
	}

	private Unit run(final Unit unit) {
		// Rewrite everything but the lambdas and their definitions, which are kept only if used.
		final Declaration[] decls = unit.getDeclarations();
		final Declaration[] rewritten = new Declaration[decls.length];
		for (int i = 0; i < decls.length; i++) {
			final Declaration d = decls[i];
			if (isDropped(d) || isLambda(d) || isDefinition(d)) {
				continue;
			}
			rewritten[i] = mRewriter.rewrite(d);
		}
		// The lambdas that are still used, directly or through the definitions of used lambdas.
		final Set<String> used = new HashSet<>();
		final Deque<String> worklist = new ArrayDeque<>();
		for (final Declaration d : rewritten) {
			if (d != null) {
				worklist.addAll(lambdasIn(d));
			}
		}
		while (!worklist.isEmpty()) {
			final String lambda = worklist.pop();
			if (used.add(lambda)) {
				worklist.addAll(lambdasIn(lambdaBody(lambda)));
			}
		}
		final List<Declaration> result = new ArrayList<>();
		for (int i = 0; i < decls.length; i++) {
			final Declaration d = decls[i];
			if (rewritten[i] != null) {
				result.add(rewritten[i]);
			} else if (isLambda(d) && used.contains(((FunctionDeclaration) d).getIdentifier())) {
				result.add(mRewriter.rewrite(d));
			} else if (isDefinition(d)) {
				final LambdaDefinition def = LambdaDefinition.of((Axiom) d);
				if (used.contains(def.lambda())) {
					result.add(triggeredDefinition(def));
				}
			}
		}
		final Unit encoded = new Unit(unit.getLocation(), result.toArray(new Declaration[result.size()]));
		ModelUtils.copyAnnotations(unit, encoded);
		return encoded;
	}

	/**
	 * {@code forall k̄, x :: {lambda(k̄)[x]} lambda(k̄)[x] == e}, with {@code e} the rewritten body.
	 */
	private Axiom triggeredDefinition(final LambdaDefinition def) {
		final Axiom ax = def.axiom();
		final ILocation loc = ax.getFormula().getLocation();
		final VarList[] params = def.parameters().stream().map(mRewriter::rewrite).toArray(VarList[]::new);
		final Expression[] captures = def.captures().stream().map(c -> new IdentifierExpression(loc, c))
				.toArray(Expression[]::new);
		final FunctionApplication head = new FunctionApplication(loc, def.lambda(), captures);
		final Expression select = new ArrayAccessExpression(loc, head,
				new Expression[] { new IdentifierExpression(loc, def.argument()) });
		final Expression triggerSelect = copy(select);
		final Expression formula = new QuantifierExpression(loc, true, def.typeParams(), params,
				new Attribute[] { new Trigger(loc, new Expression[] { triggerSelect }) },
				new BinaryExpression(loc, BinaryExpression.Operator.COMPEQ, select, lambdaBody(def.lambda())));
		final Axiom result = new Axiom(ax.getLocation(), ax.getAttributes(), formula);
		ModelUtils.copyAnnotations(ax, result);
		return result;
	}

	// ---------------------------------------------------------------- rewriting

	/** The body of the definition of {@code lambda}, rewritten. */
	private Expression lambdaBody(final String lambda) {
		if (mLambdaBodies.containsKey(lambda)) {
			final Expression body = mLambdaBodies.get(lambda);
			if (body == null) {
				throw new StrataExporterException("The definition of the lambda " + lambda + " refers to itself");
			}
			return body;
		}
		mLambdaBodies.put(lambda, null);
		final Expression body = mRewriter.rewrite(mDefinitions.get(lambda).body());
		mLambdaBodies.put(lambda, body);
		return body;
	}

	/** The body of the function {@code name}, which is inlined, rewritten. */
	private Expression functionBody(final String name) {
		if (mFunctionBodies.containsKey(name)) {
			final Expression body = mFunctionBodies.get(name);
			if (body == null) {
				throw new StrataExporterException("The body of the function " + name + " applies it");
			}
			return body;
		}
		mFunctionBodies.put(name, null);
		final Expression body = mRewriter.rewrite(mInlined.get(name).getBody());
		mFunctionBodies.put(name, body);
		return body;
	}

	/**
	 * {@code body} with the variables {@code names} replaced by {@code values}, without capture, as a fresh copy, and
	 * normalized again: the values may turn applications in {@code body} into redexes.
	 */
	private Expression instantiate(final Expression body, final List<String> names, final Expression[] values) {
		if (names.size() != values.length) {
			throw new StrataExporterException("Wrong number of arguments: " + names + " and " + Arrays.toString(values));
		}
		final Map<String, Expression> subst = new HashMap<>();
		for (int i = 0; i < values.length; i++) {
			subst.put(names.get(i), values[i]);
		}
		return mRewriter.rewrite(copy(new BoogieSubstitution(subst) {
			Expression apply(final Expression e) {
				return processExpression(e);
			}
		}.apply(body)));
	}

	/**
	 * The rewriting of declarations, types and expressions; see the class comment.
	 */
	private final class Rewriter extends BoogieTransformer {

		Declaration rewrite(final Declaration d) {
			return processDeclaration(d);
		}

		Expression rewrite(final Expression e) {
			return processExpression(e);
		}

		VarList rewrite(final VarList vl) {
			return processVarList(vl);
		}

		@Override
		protected ASTType processType(final ASTType type) {
			if (type instanceof final NamedType nt && nt.getName().equals(mArrow)) {
				final ASTType[] args = nt.getTypeArgs();
				if (args == null || args.length != 2) {
					throw new StrataExporterException("A function type with " + (args == null ? 0 : args.length)
							+ " type arguments instead of 2");
				}
				final ArrayType result = new ArrayType(nt.getLocation(), new String[0],
						new ASTType[] { processType(args[0]) }, processType(args[1]));
				ModelUtils.copyAnnotations(nt, result);
				return result;
			}
			return super.processType(type);
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			Expression e = super.processExpression(expr);
			if (e instanceof final FunctionApplication app) {
				if (APPLY.equals(app.getIdentifier())) {
					if (app.getArguments().length != 2) {
						throw new StrataExporterException("`$apply` with " + app.getArguments().length
								+ " arguments instead of 2");
					}
					e = annotated(app, new ArrayAccessExpression(app.getLocation(), app.getArguments()[0],
							new Expression[] { app.getArguments()[1] }));
				} else if (mInlined.containsKey(app.getIdentifier())) {
					final FunctionDeclaration f = mInlined.get(app.getIdentifier());
					e = instantiate(functionBody(f.getIdentifier()), parameterNames(f.getInParams()),
							app.getArguments());
				}
			}
			if (e instanceof final ArrayAccessExpression select && select.getIndices().length == 1
					&& select.getArray() instanceof final FunctionApplication head
					&& mDefinitions.containsKey(head.getIdentifier())) {
				final LambdaDefinition def = mDefinitions.get(head.getIdentifier());
				final List<String> names = new ArrayList<>(def.captures());
				names.add(def.argument());
				final Expression[] values = Arrays.copyOf(head.getArguments(), head.getArguments().length + 1);
				values[values.length - 1] = select.getIndices()[0];
				e = instantiate(lambdaBody(def.lambda()), names, values);
			}
			if (e instanceof final QuantifierExpression q) {
				e = withValidTriggers(q);
			}
			return e;
		}
	}

	/**
	 * {@code q} without the trigger groups that, after rewriting, contain a term that is neither a function
	 * application nor a map select, which is not a valid pattern (e.g. after a beta-reduction).
	 */
	private static Expression withValidTriggers(final QuantifierExpression q) {
		final Attribute[] attrs = q.getAttributes();
		if (attrs == null) {
			return q;
		}
		final List<Attribute> kept = new ArrayList<>();
		for (final Attribute a : attrs) {
			if (a instanceof final Trigger t && !Arrays.stream(t.getTriggers())
					.allMatch(x -> x instanceof FunctionApplication || x instanceof ArrayAccessExpression)) {
				continue;
			}
			kept.add(a);
		}
		if (kept.size() == attrs.length) {
			return q;
		}
		return annotated(q, new QuantifierExpression(q.getLocation(), q.isUniversal(), q.getTypeParams(),
				q.getParameters(), kept.toArray(new Attribute[kept.size()]), q.getSubformula()));
	}

	// ---------------------------------------------------------------- helpers

	private boolean isDropped(final Declaration d) {
		final Attribute[] attrs = d.getAttributes();
		return d instanceof final TypeDeclaration td && td.getIdentifier().equals(mArrow)
				|| d instanceof FunctionDeclaration
						&& StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_APPLY);
	}

	private static boolean isLambda(final Declaration d) {
		return d instanceof FunctionDeclaration
				&& StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_LAMBDA);
	}

	private static boolean isDefinition(final Declaration d) {
		return d instanceof Axiom
				&& StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_LAMBDA_DEF);
	}

	/** The lifted lambdas that {@code node} applies. */
	private Set<String> lambdasIn(final de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode node) {
		final Set<String> result = new HashSet<>();
		node.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				if (mDefinitions.containsKey(app.getIdentifier())) {
					result.add(app.getIdentifier());
				}
				return true;
			}
		});
		return result;
	}

	private static boolean mentionsArrow(final FunctionDeclaration f, final String arrow) {
		final boolean[] found = { false };
		final GeneratedBoogieAstVisitor visitor = new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final NamedType t) {
				if (t.getName().equals(arrow)) {
					found[0] = true;
				}
				return !found[0];
			}
		};
		for (final VarList vl : f.getInParams()) {
			vl.getType().accept(visitor);
		}
		f.getOutParam().getType().accept(visitor);
		return found[0];
	}

	private static List<String> parameterNames(final VarList[] params) {
		final List<String> names = new ArrayList<>();
		for (final VarList vl : params) {
			names.addAll(Arrays.asList(vl.getIdentifiers()));
		}
		return names;
	}

	/** A copy of {@code e} that shares no node with it. */
	private static Expression copy(final Expression e) {
		return new BoogieAstCopier() {
			Expression apply(final Expression x) {
				return processExpression(x);
			}
		}.apply(e);
	}

	private static <T extends Expression> T annotated(final Expression old, final T replacement) {
		ModelUtils.copyAnnotations(old, replacement);
		return replacement;
	}
}
