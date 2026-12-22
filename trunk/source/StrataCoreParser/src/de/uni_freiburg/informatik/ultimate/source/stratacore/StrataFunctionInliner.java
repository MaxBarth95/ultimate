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

import java.util.ArrayList;
import java.util.Arrays;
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
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Trigger;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;

/**
 * Inlines the functions whose body has a quantifier over a datatype (docs/strata-frontend/pruning.md, part 3).
 *
 * {@link StrataSupportChecker} judges a quantifier over a datatype by where it is used: Ultimate can prove a
 * {@code forall} and assume an {@code exists}, with the exporter's facts as a guard, but not the other way round. A
 * function body is used wherever the function is applied, in formulas of either polarity, so the checker rejects such a
 * quantifier in a function body even if every application is in a position where it would be accepted. The frame
 * condition of a Strata-Solidity function, {@code forall o : Composite, f : Field :: ...}, is such a body, and is only
 * ever asserted.
 *
 * This class does first what Ultimate's FunctionInliner does later anyway: every application of such a function
 * becomes its body with the arguments substituted (simultaneously and without capture), and the function is dropped.
 * The checker then judges each quantifier where it is used. A function that applies an inlined function is inlined in
 * turn. Function bodies are not recursive (Boogie does not allow it; Strata's recursive functions are axioms), so this
 * ends. Trigger groups that are no longer valid patterns after inlining are dropped, which keeps the meaning.
 */
public final class StrataFunctionInliner {

	/** The unit with the functions inlined, and their names. */
	public record Result(Unit unit, List<String> inlined) {
	}

	private final Map<String, FunctionDeclaration> mInlined;
	/** The bodies of inlined functions after inlining; null while one is being inlined. */
	private final Map<String, Expression> mBodies = new HashMap<>();
	private final Inliner mInliner = new Inliner();

	private StrataFunctionInliner(final Map<String, FunctionDeclaration> inlined) {
		mInlined = inlined;
	}

	/**
	 * @return {@code unit} with every function whose body has a quantifier over a datatype, or applies such a function,
	 *         inlined; see the class comment
	 */
	public static Result inline(final Unit unit) {
		final Set<String> datatypes = new HashSet<>();
		final Map<String, FunctionDeclaration> withBody = new LinkedHashMap<>();
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final TypeDeclaration td
					&& StrataSupportChecker.hasAttribute(td.getAttributes(), StrataSupportChecker.ATTR_DATATYPE)) {
				datatypes.add(td.getIdentifier());
			} else if (d instanceof final FunctionDeclaration f && f.getBody() != null) {
				withBody.put(f.getIdentifier(), f);
			}
		}
		final Map<String, FunctionDeclaration> inlined = new LinkedHashMap<>();
		for (final FunctionDeclaration f : withBody.values()) {
			if (quantifiesOverDatatype(f.getBody(), datatypes)) {
				inlined.put(f.getIdentifier(), f);
			}
		}
		boolean changed = !inlined.isEmpty();
		while (changed) {
			changed = false;
			for (final FunctionDeclaration f : withBody.values()) {
				if (!inlined.containsKey(f.getIdentifier()) && applies(f.getBody(), inlined.keySet())) {
					inlined.put(f.getIdentifier(), f);
					changed = true;
				}
			}
		}
		if (inlined.isEmpty()) {
			return new Result(unit, List.of());
		}
		for (final FunctionDeclaration f : inlined.values()) {
			if (f.getTypeParams().length > 0) {
				throw new StrataExporterException("Cannot inline the polymorphic function " + f.getIdentifier()
						+ ", whose body has a quantifier over a datatype");
			}
		}
		return new StrataFunctionInliner(inlined).run(unit);
	}

	private Result run(final Unit unit) {
		final List<Declaration> kept = new ArrayList<>();
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final FunctionDeclaration f && mInlined.containsKey(f.getIdentifier())) {
				continue;
			}
			final Declaration result = mInliner.processDeclaration(d);
			if (result != d) {
				ModelUtils.copyAnnotations(d, result);
			}
			kept.add(result);
		}
		final Unit result = new Unit(unit.getLocation(), kept.toArray(new Declaration[kept.size()]));
		ModelUtils.copyAnnotations(unit, result);
		return new Result(result, new ArrayList<>(mInlined.keySet()));
	}

	/** The body of the inlined function {@code name}, with the functions it applies inlined. */
	private Expression body(final String name) {
		if (mBodies.containsKey(name)) {
			final Expression body = mBodies.get(name);
			if (body == null) {
				throw new StrataExporterException("The body of the function " + name + " applies it");
			}
			return body;
		}
		mBodies.put(name, null);
		final Expression body = mInliner.processExpression(mInlined.get(name).getBody());
		mBodies.put(name, body);
		return body;
	}

	private final class Inliner extends BoogieTransformer {
		@Override
		protected Declaration processDeclaration(final Declaration decl) {
			return super.processDeclaration(decl);
		}

		@Override
		public Expression processExpression(final Expression expr) {
			Expression e = super.processExpression(expr);
			if (e instanceof final FunctionApplication app && mInlined.containsKey(app.getIdentifier())) {
				e = instantiate(app);
			}
			if (e instanceof final QuantifierExpression q) {
				e = withValidTriggers(q);
			}
			return e;
		}
	}

	/** The body of the function that {@code app} applies, with its arguments, as a fresh copy. */
	private Expression instantiate(final FunctionApplication app) {
		final FunctionDeclaration f = mInlined.get(app.getIdentifier());
		final List<String> names = new ArrayList<>();
		for (final VarList vl : f.getInParams()) {
			if (vl.getIdentifiers().length == 0) {
				throw new StrataExporterException("Cannot inline the function " + f.getIdentifier()
						+ ", which has an unnamed parameter");
			}
			names.addAll(Arrays.asList(vl.getIdentifiers()));
		}
		final Expression[] args = app.getArguments();
		if (names.size() != args.length) {
			throw new StrataExporterException("The function " + f.getIdentifier() + " has " + names.size()
					+ " parameters and is applied to " + args.length + " arguments");
		}
		final Map<String, Expression> subst = new HashMap<>();
		for (int i = 0; i < args.length; i++) {
			subst.put(names.get(i), args[i]);
		}
		final Expression substituted = new BoogieSubstitution(subst) {
			Expression apply(final Expression x) {
				return processExpression(x);
			}
		}.apply(body(f.getIdentifier()));
		return new BoogieAstCopier() {
			Expression apply(final Expression x) {
				return processExpression(x);
			}
		}.apply(substituted);
	}

	/**
	 * {@code q} without the trigger groups that contain a term that is neither a function application nor a map
	 * select, which is not a valid pattern (after inlining).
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
		final QuantifierExpression result = new QuantifierExpression(q.getLocation(), q.isUniversal(),
				q.getTypeParams(), q.getParameters(), kept.toArray(new Attribute[kept.size()]), q.getSubformula());
		ModelUtils.copyAnnotations(q, result);
		return result;
	}

	private static boolean quantifiesOverDatatype(final Expression e, final Set<String> datatypes) {
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				for (final VarList vl : q.getParameters()) {
					if (mentions(vl.getType(), datatypes)) {
						found[0] = true;
					}
				}
				return !found[0];
			}
		});
		return found[0];
	}

	private static boolean mentions(final ASTType t, final Set<String> datatypes) {
		if (t instanceof final NamedType nt) {
			return datatypes.contains(nt.getName())
					|| nt.getTypeArgs() != null && Arrays.stream(nt.getTypeArgs()).anyMatch(a -> mentions(a, datatypes));
		}
		if (t instanceof final ArrayType at) {
			return mentions(at.getValueType(), datatypes)
					|| Arrays.stream(at.getIndexTypes()).anyMatch(a -> mentions(a, datatypes));
		}
		return false;
	}

	private static boolean applies(final Expression e, final Set<String> functions) {
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				if (functions.contains(app.getIdentifier())) {
					found[0] = true;
				}
				return !found[0];
			}
		});
		return found[0];
	}
}
