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
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssertStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssignmentStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssumeStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Body;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.CallStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ConstDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.EnsuresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfThenElseExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedAttribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.RequiresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Specification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.StringLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.LineInfo;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.ProcedureInfo;

/**
 * Decides which parts of the exporter's Boogie Ultimate can verify, and adapts the Boogie to Ultimate.
 *
 * By the design rule in {@code docs/strata-frontend/PLAN.md}, "Who supports what", the exporter writes everything
 * Strata supports, with the same meaning, and marks the constructs that Boogie has no syntax for with
 * {@code {:strata_...}} attributes. This class rejects what Ultimate does not support, so that Ultimate never gives a
 * wrong verdict (see {@code LIMITATIONS.md}), and makes two changes that only Ultimate needs:
 * <ul>
 * <li>It drops the defining axioms of {@code rec} functions ({@code {:strata_rec_def}}): z3 builds no model for one,
 * so every satisfiable query runs into the solver timeout. Ultimate gets the values of ground applications instead
 * ({@code {:strata_rec_value}}), and an application to arguments that are not ground is rejected: the uninterpreted
 * function could take values the real one never takes, which could give a false UNSAFE.</li>
 * <li>In a termination lemma ({@code {:strata_termination}}) it drops the hypotheses that are quantifiers about the
 * rank functions ({@code {:strata_rank}}). Dropping a hypothesis only makes the lemma harder to prove, and the
 * datatype facts give the instances that a structural recursion needs.</li>
 * </ul>
 * It rejects:
 * <ul>
 * <li>a call from a procedure to one with a body declared after a Strata axiom or {@code distinct} that follows the
 * caller: {@link StrataAxiomScope} gives such an axiom Strata's scope, which a call into the later body would break;
 * </li>
 * <li>{@code rec} functions marked unverified, without parameters or without a body, applications of {@code rec}
 * functions to arguments that are not ground, and ground applications whose value the exporter did not compute
 * ({@code {:strata_rec_no_value}});</li>
 * <li>a quantifier over a datatype ({@code {:strata_datatype}}) that needs a witness: with existential force in a
 * formula that is proved, or with universal force in a formula that is assumed. The datatype facts describe only the
 * terms the program mentions, so a witness that it does not mention is missed;</li>
 * <li>a quantifier over a type that contains a function type: a solver's model may contain only some of the
 * functions, so a counterexample could be spurious. The quantifier of a lambda's definition
 * ({@code {:strata_lambda_def}}) is exempt (docs/strata-frontend/LAMBDAS.md).</li>
 * </ul>
 * Given a {@link StrataOverapproximator} that is switched on, strings, applications of {@code rec} functions to
 * arguments that are not ground, and axioms with datatype quantifiers that need a witness are not rejected: that class
 * over-approximates and flags them (docs/strata-frontend/OVERAPPROX.md).
 * Function types, lifted lambdas and their definitions pass; {@link StrataLambdaEncoder} turns them into Boogie that
 * Ultimate translates. The body of a lambda is checked like a function body.
 * The checker runs on the Boogie as parsed, before its locations are replaced by Strata locations.
 */
public final class StrataSupportChecker {

	public static final String ATTR_AXIOM = "strata_axiom";
	public static final String ATTR_DISTINCT = "strata_distinct";
	public static final String ATTR_REC = "strata_rec";
	public static final String ATTR_REC_DEF = "strata_rec_def";
	public static final String ATTR_REC_VALUE = "strata_rec_value";
	public static final String ATTR_REC_NO_VALUE = "strata_rec_no_value";
	public static final String ATTR_DATATYPE = "strata_datatype";
	public static final String ATTR_RANK = "strata_rank";
	public static final String ATTR_GENERATED = "strata_generated";
	public static final String ATTR_TERMINATION = "strata_termination";
	public static final String ATTR_COVER = "strata_cover";
	public static final String ATTR_TYPE = "strata_type";
	public static final String ATTR_OP = "strata_op";
	public static final String ATTR_STRING = "strata_string";
	public static final String ATTR_LITERAL = "strata_literal";
	public static final String ATTR_LAMBDA = "strata_lambda";
	public static final String ATTR_LAMBDA_DEF = "strata_lambda_def";
	public static final String ATTR_APPLY = "strata_apply";
	public static final String ATTR_CONSTRUCTOR = "strata_constructor";

	/** The {@code strata_type} of function types. */
	public static final String ARROW = "arrow";

	private static final String UNVERIFIED = "unverified";
	/**
	 * The {@code generated} kind of the exporter's {@code assume} of datatype facts, which needs no witness check. Other
	 * generated assumptions, e.g. a callee's free preconditions ({@code freeRequires}), are checked like any assumption.
	 */
	private static final String GENERATED_DATATYPE_FACTS = "datatypeFacts";
	private static final String VALUE_PLACE = "in a value or condition that later claims can depend on either way";
	private static final String PROVED_PLACE = "in a formula that is proved";

	/**
	 * An unsupported construct: the message and the Strata location.
	 */
	public record Rejection(String message, ILocation location) {
	}

	/**
	 * The result: the Boogie unit for Ultimate, and what was rejected. If anything was rejected, the unit must not be
	 * verified.
	 */
	public record Result(Unit unit, List<Rejection> rejections) {
	}

	/** Polarity of a subformula. */
	private enum Pol {
		POS, NEG, BOTH;

		Pol flip() {
			return this == POS ? NEG : this == NEG ? POS : BOTH;
		}
	}

	/** How a formula is used: proved, assumed, or both. */
	private enum Role {
		PROVED, ASSUMED, BOTH
	}

	private final StrataSourceMap mMap;
	private final Set<Rejection> mRejections = new LinkedHashSet<>();
	private final Set<String> mDatatypes = new HashSet<>();
	private final Set<String> mRankFunctions = new HashSet<>();
	private final Set<String> mConstants = new HashSet<>();
	private final Map<String, FunctionDeclaration> mRecFunctions = new HashMap<>();
	/** Datatype terms that the exporter's facts do not cover exactly (plans/strata-datatype-terms.md). */
	private StrataDatatypeTerms mTerms;
	/** What is over-approximated instead of rejected (StrataOverapproximator). */
	private final StrataOverapproximator mOverapprox;
	/** While not null, rejections go here instead of into {@link #mRejections}. */
	private List<Rejection> mDiverted;

	private StrataSupportChecker(final StrataSourceMap map, final StrataOverapproximator overapprox) {
		mMap = map;
		mOverapprox = overapprox;
	}

	public static Result check(final Unit unit, final StrataSourceMap map) {
		return check(unit, map, StrataOverapproximator.disabled());
	}

	/**
	 * As {@link #check(Unit, StrataSourceMap)}, but accepts what {@code overapprox} over-approximates, and records
	 * there the axioms whose datatype quantifiers would be rejected.
	 */
	public static Result check(final Unit unit, final StrataSourceMap map, final StrataOverapproximator overapprox) {
		return new StrataSupportChecker(map, overapprox).run(unit);
	}

	private Result run(final Unit unit) {
		final Declaration[] decls = unit.getDeclarations();
		final Set<String> recDefs = new HashSet<>();
		for (final Declaration d : decls) {
			if (d instanceof TypeDeclaration && hasAttribute(d.getAttributes(), ATTR_DATATYPE)) {
				mDatatypes.add(((TypeDeclaration) d).getIdentifier());
			} else if (d instanceof ConstDeclaration) {
				mConstants.addAll(Arrays.asList(((ConstDeclaration) d).getVarList().getIdentifiers()));
			} else if (d instanceof FunctionDeclaration) {
				final FunctionDeclaration f = (FunctionDeclaration) d;
				if (hasAttribute(f.getAttributes(), ATTR_RANK)) {
					mRankFunctions.add(f.getIdentifier());
				}
				if (hasAttribute(f.getAttributes(), ATTR_REC)) {
					mRecFunctions.put(f.getIdentifier(), f);
				}
			} else if (d instanceof Axiom) {
				final String def = attributeString(d.getAttributes(), ATTR_REC_DEF);
				if (def != null) {
					recDefs.add(def);
				}
			}
		}
		checkRecFunctions(recDefs);
		checkPolymorphism(unit);
		checkOpaque(unit);
		checkFunctionTypeQuantifiers(unit);
		mTerms = StrataDatatypeTerms.analyze(unit, mMap);
		for (final StrataDatatypeTerms.Finding f : mTerms.functionTypesWithDatatypeResult(unit, this::typeString)) {
			reject(f.message(), f.node());
		}

		final List<Declaration> kept = new ArrayList<>();
		for (final Declaration d : decls) {
			if (d instanceof Axiom) {
				final Axiom ax = (Axiom) d;
				final Attribute[] attrs = ax.getAttributes();
				if (attributeString(attrs, ATTR_REC_DEF) != null) {
					continue;
				}
				if (hasAttribute(attrs, ATTR_LAMBDA_DEF)) {
					// The definition of a lifted lambda. Its body is a value, like a function body; the quantifier
					// over the captures and the argument is a definition (LAMBDAS.md, section 5.3).
					final Expression body = lambdaDefinitionBody(ax);
					checkRecApplications(body);
					checkWitnesses(body, Pol.BOTH, Role.PROVED,
							"in the body of a lambda, which is a value that claims can use either way");
					final Expression term = mTerms.lambdaBodyTerm(ax);
					if (term != null) {
						reject("unsupported: lambda whose body has the datatype term `" + mTerms.text(term)
								+ "`: the exporter writes no datatype facts for the terms of a lambda's body, so a "
								+ "claim about its value could get a false counterexample (a false UNSAFE)", ax);
					}
					kept.add(ax);
					continue;
				}
				if (hasAttribute(attrs, ATTR_REC_NO_VALUE)) {
					reject("unsupported: " + attributeString(attrs, ATTR_REC_NO_VALUE), ax);
				} else if (!hasAttribute(attrs, ATTR_REC_VALUE)) {
					checkAxiom(ax, attrs);
				}
			} else if (d instanceof Procedure) {
				Procedure proc = (Procedure) d;
				if (proc.getBody() != null && hasAttribute(proc.getAttributes(), ATTR_TERMINATION)) {
					proc = dropRankHypotheses(proc);
				}
				checkProcedure(proc);
				kept.add(proc);
				continue;
			} else if (d instanceof FunctionDeclaration) {
				final FunctionDeclaration f = (FunctionDeclaration) d;
				if (f.getBody() != null) {
					checkRecApplications(f.getBody());
					checkWitnesses(f.getBody(), Pol.BOTH, Role.PROVED,
							"in a function body, which Ultimate expands in formulas of either polarity");
				}
			}
			kept.add(d);
		}
		// An axiom after a procedure or lemma gets Strata's scope (StrataAxiomScope), except across a call.
		StrataAxiomScope.rejectCallsAcross(kept, this::reject, this::describe);
		final Unit result = new Unit(unit.getLocation(), kept.toArray(new Declaration[kept.size()]));
		ModelUtils.copyAnnotations(unit, result);
		return new Result(result, new ArrayList<>(mRejections));
	}

	// ---------------------------------------------------------------- rec functions

	private void checkRecFunctions(final Set<String> recDefs) {
		for (final FunctionDeclaration f : mRecFunctions.values()) {
			final String name = strataName(f.getIdentifier());
			if (UNVERIFIED.equals(attributeString(f.getAttributes(), ATTR_REC))) {
				reject("unsupported: `rec` function `" + name + "` marked unverified: Strata checks no termination "
						+ "for it, so its definition may have no model, and Strata's verdicts then hold vacuously", f);
			}
			if (parameterCount(f.getInParams()) == 0) {
				reject("unsupported: `rec` function `" + name + "` without parameters", f);
			}
			if (!recDefs.contains(f.getIdentifier())) {
				reject("unsupported: `rec` function `" + name + "` without a body", f);
			}
		}
	}

	/**
	 * Rejects each application of a {@code rec} function to arguments that are not ground, that is, that mention a
	 * variable (a parameter, a local or a bound variable) rather than only literals, constants and function
	 * applications.
	 */
	private void checkRecApplications(final BoogieASTNode node) {
		if (mRecFunctions.isEmpty()) {
			return;
		}
		node.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				if (mRecFunctions.containsKey(app.getIdentifier()) && !isGround(app.getArguments())
						&& !mOverapprox.acceptsSymbolicRecApplications()) {
					reject("unsupported: application of `rec` function `" + strataName(app.getIdentifier())
							+ "` to arguments that are not ground values (literals and constructor terms): Ultimate "
							+ "gets the function without its definition, and its value only for ground arguments, "
							+ "which the exporter computes; elsewhere the uninterpreted function can take values "
							+ "the real one never takes, which could give a false UNSAFE", app);
				}
				return true;
			}
		});
	}

	private boolean isGround(final Expression[] args) {
		final boolean[] ground = { true };
		for (final Expression a : args) {
			a.accept(new GeneratedBoogieAstVisitor() {
				@Override
				public boolean visit(final IdentifierExpression id) {
					if (!mConstants.contains(id.getIdentifier())) {
						ground[0] = false;
					}
					return true;
				}
			});
		}
		return ground[0];
	}

	// ---------------------------------------------------------------- type parameters

	/**
	 * Rejects type parameters: of types and datatypes, functions, procedures and lemmas, and quantifiers that bind
	 * type variables. Ultimate's Boogie parses them, but its translation does not support them. One rejection per
	 * Strata location: the functions of a datatype share its location.
	 */
	private void checkPolymorphism(final Unit unit) {
		final Set<String> seen = new HashSet<>();
		final java.util.function.BiConsumer<String, BoogieASTNode> once = (message, node) -> {
			final ILocation loc = mMap.getLocation(node.getLocation().getStartLine());
			if (seen.add(loc.getStartLine() + ":" + loc.getStartColumn() + "-" + loc.getEndLine() + ":"
					+ loc.getEndColumn())) {
				reject(message, node);
			}
		};
		for (final Declaration d : unit.getDeclarations()) {
			if (isOpaque(d)) {
				// Strata's own types and operators (rejected as such, checkOpaque), and the generic `arrow` and
				// `$apply`, which StrataLambdaEncoder replaces by map types and map selects.
				continue;
			}
			if (d instanceof TypeDeclaration && ((TypeDeclaration) d).getTypeParams().length > 0) {
				final TypeDeclaration td = (TypeDeclaration) d;
				final String name = strataTypeName(td.getIdentifier());
				once.accept(hasAttribute(td.getAttributes(), ATTR_DATATYPE)
						? "unsupported: datatype `" + name + "` with type parameters"
						: "unsupported: type `" + name + "` with parameters", td);
			} else if (d instanceof FunctionDeclaration && ((FunctionDeclaration) d).getTypeParams().length > 0) {
				once.accept("unsupported: polymorphic function `" + strataName(((FunctionDeclaration) d).getIdentifier())
						+ "`", d);
			} else if (d instanceof Procedure && ((Procedure) d).getTypeParams().length > 0) {
				final Procedure p = (Procedure) d;
				final ProcedureInfo info = mMap.getProcedures().get(p.getIdentifier());
				final boolean lemma = info != null && "lemma".equals(info.info().kind());
				final String name = info == null ? p.getIdentifier() : info.info().name();
				once.accept("unsupported: polymorphic " + (lemma ? "lemma" : "procedure") + " `" + name + "`", p);
			}
		}
		final GeneratedBoogieAstVisitor quantifiers = new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				if (q.getTypeParams().length > 0) {
					once.accept("unsupported: quantifier over a type variable", q);
				}
				return true;
			}
		};
		for (final Declaration d : unit.getDeclarations()) {
			if (!isOpaque(d)) {
				d.accept(quantifiers);
			}
		}
	}

	/**
	 * Whether {@code d} is a declaration the exporter writes for Strata's own types and operators, which
	 * {@link #checkOpaque} rejects as such, or the generic function type {@code arrow} and its application
	 * {@code $apply}, which {@link StrataLambdaEncoder} replaces. Lifted lambdas and their definitions are not opaque:
	 * they are checked like any other function and axiom.
	 */
	private static boolean isOpaque(final Declaration d) {
		final Attribute[] attrs = d.getAttributes();
		return hasAttribute(attrs, ATTR_TYPE) || hasAttribute(attrs, ATTR_OP) || hasAttribute(attrs, ATTR_APPLY);
	}

	// ---------------------------------------------------------------- quantifiers over function types

	/**
	 * Rejects each quantifier that binds a variable whose type contains a function type: directly, as the argument
	 * of a type or a map, or through the fields of a datatype. A solver's model may contain only some of the functions
	 * of a function type, so a quantifier over all of them can hold in the model and fail for the real functions: a
	 * counterexample built on it could be spurious. Strata reports such models as unknown; Ultimate cannot, so the
	 * quantifier is rejected (LAMBDAS.md, section 5.3).
	 *
	 * The quantifier of a lambda's definition ({@code strata_lambda_def}) is exempt, since the definition extends every
	 * model to all functions; its body is checked.
	 */
	private void checkFunctionTypeQuantifiers(final Unit unit) {
		String arrow = null;
		final Map<String, List<ASTType>> fieldTypes = new HashMap<>();
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final TypeDeclaration td && ARROW.equals(attributeString(td.getAttributes(), ATTR_TYPE))) {
				arrow = td.getIdentifier();
			} else if (d instanceof final FunctionDeclaration f && hasAttribute(f.getAttributes(), ATTR_CONSTRUCTOR)
					&& f.getOutParam().getType() instanceof final NamedType out) {
				final List<ASTType> fields = fieldTypes.computeIfAbsent(out.getName(), k -> new ArrayList<>());
				for (final VarList vl : f.getInParams()) {
					for (int i = 0; i < vl.getIdentifiers().length; i++) {
						fields.add(vl.getType());
					}
				}
			}
		}
		if (arrow == null) {
			return;
		}
		final String arrowName = arrow;
		final GeneratedBoogieAstVisitor quantifiers = new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				for (final VarList vl : q.getParameters()) {
					if (containsFunctionType(vl.getType(), arrowName, fieldTypes, new HashSet<>())) {
						reject("unsupported: `" + (q.isUniversal() ? "forall" : "exists") + "` over `"
								+ typeString(vl.getType()) + "`, a type that contains a function type: a solver's "
								+ "model may contain only some of the functions, so a quantifier over all of them can "
								+ "hold in the model and fail for the real functions, which could give a false UNSAFE "
								+ "(Strata reports such models as unknown)", q);
						break;
					}
				}
				return true;
			}
		};
		for (final Declaration d : unit.getDeclarations()) {
			if (isOpaque(d)) {
				continue;
			}
			if (d instanceof final Axiom ax && hasAttribute(ax.getAttributes(), ATTR_LAMBDA_DEF)) {
				lambdaDefinitionBody(ax).accept(quantifiers);
			} else {
				d.accept(quantifiers);
			}
		}
	}

	private static boolean containsFunctionType(final ASTType type, final String arrow,
			final Map<String, List<ASTType>> fieldTypes, final Set<String> visitedDatatypes) {
		if (type instanceof final NamedType nt) {
			if (nt.getName().equals(arrow)) {
				return true;
			}
			if (nt.getTypeArgs() != null) {
				for (final ASTType a : nt.getTypeArgs()) {
					if (containsFunctionType(a, arrow, fieldTypes, visitedDatatypes)) {
						return true;
					}
				}
			}
			final List<ASTType> fields = fieldTypes.get(nt.getName());
			if (fields != null && visitedDatatypes.add(nt.getName())) {
				for (final ASTType f : fields) {
					if (containsFunctionType(f, arrow, fieldTypes, visitedDatatypes)) {
						return true;
					}
				}
			}
			return false;
		}
		if (type instanceof final ArrayType at) {
			if (containsFunctionType(at.getValueType(), arrow, fieldTypes, visitedDatatypes)) {
				return true;
			}
			for (final ASTType i : at.getIndexTypes()) {
				if (containsFunctionType(i, arrow, fieldTypes, visitedDatatypes)) {
					return true;
				}
			}
		}
		return false;
	}

	/** The body of a lambda's definition; throws if the definition does not have the exporter's form. */
	private static Expression lambdaDefinitionBody(final Axiom ax) {
		return StrataLambdaEncoder.LambdaDefinition.of(ax).body();
	}

	// ---------------------------------------------------------------- Strata's own types, operators, literals

	/**
	 * Rejects what the exporter writes for Strata's own types, operators and literals that Boogie has no counterpart
	 * for (strings, regular expressions, sequences, sets, other map operations): uninterpreted declarations marked
	 * {@code strata_type}, {@code strata_op}, {@code strata_string} and {@code strata_literal}. Each is located at
	 * its first use.
	 */
	private void checkOpaque(final Unit unit) {
		for (final Declaration d : unit.getDeclarations()) {
			final Attribute[] attrs = d.getAttributes();
			if (mOverapprox.accepts(unit, d)) {
				// strings: over-approximated (StrataOverapproximator)
				continue;
			}
			if (d instanceof TypeDeclaration && hasAttribute(attrs, ATTR_TYPE)) {
				final String name = attributeString(attrs, ATTR_TYPE);
				if (ARROW.equals(name)) {
					// Function types: StrataLambdaEncoder makes them map types.
					continue;
				}
				reject("unsupported: type `" + name + "`" + theory(name), d);
			} else if (d instanceof FunctionDeclaration && hasAttribute(attrs, ATTR_OP)) {
				final String name = attributeString(attrs, ATTR_OP);
				reject("unsupported: operation `" + name + "`" + theory(name), d);
			} else if (d instanceof ConstDeclaration && hasAttribute(attrs, ATTR_STRING)) {
				reject("unsupported: string literal (strings are not supported)", d);
			} else if (d instanceof ConstDeclaration && hasAttribute(attrs, ATTR_LITERAL)) {
				reject("unsupported: literal `" + attributeString(attrs, ATTR_LITERAL) + "`", d);
			}
		}
	}

	/**
	 * What Ultimate lacks for Strata's type or operator {@code name}, for messages.
	 */
	private static String theory(final String name) {
		final String n = name == null ? "" : name;
		if (n.contains("RegEx")) {
			// a string operation that takes or gives a regular expression (Str.InRegEx, Str.ToRegEx)
			return " (regular expressions are not supported)";
		}
		if (n.endsWith("string") || n.endsWith("String") || n.matches("(Str|CpStr|U8Str|U16Str|U32Str)\\..*")) {
			return " (strings are not supported)";
		}
		if ("regex".equals(n) || n.startsWith("Re.")) {
			return " (regular expressions are not supported)";
		}
		if ("Sequence".equals(n) || n.startsWith("Sequence.")) {
			return " (sequences are not supported)";
		}
		if ("Set".equals(n) || n.startsWith("Set.")) {
			return " (sets are not supported)";
		}
		if (n.startsWith("Map.")) {
			return " (only select, update and constant maps are supported)";
		}
		return " (Strata's own, which Ultimate does not support)";
	}

	// ---------------------------------------------------------------- axioms

	private void checkAxiom(final Axiom ax, final Attribute[] attrs) {
		final boolean isAxiom = hasAttribute(attrs, ATTR_AXIOM);
		final boolean isDistinct = hasAttribute(attrs, ATTR_DISTINCT);
		checkRecApplications(ax.getFormula());
		if (mOverapprox.acceptsDatatypeQuantifiersInAxioms()) {
			mDiverted = new ArrayList<>();
		}
		try {
			if (isDistinct) {
				checkWitnesses(ax.getFormula(), Pol.BOTH, Role.BOTH, "in a `distinct`");
			} else if (isAxiom) {
				checkWitnesses(ax.getFormula(), Pol.POS, Role.ASSUMED, "in an axiom");
			} else {
				// The exporter's own axioms: the values of constants and datatype facts.
				checkWitnesses(ax.getFormula(), Pol.BOTH, Role.PROVED,
						"in the value of a constant, which claims can use either way");
			}
		} finally {
			final List<Rejection> diverted = mDiverted;
			mDiverted = null;
			if (diverted != null && !diverted.isEmpty()) {
				// over-approximated instead: the axiom is dropped or kept, with a program-wide flag
				mOverapprox.recordDatatypeAxiom(ax, diverted.stream().map(Rejection::message).toList());
			}
		}
	}

	private String describe(final Procedure proc) {
		final ProcedureInfo info = mMap.getProcedures().get(proc.getIdentifier());
		final String name = info == null ? proc.getIdentifier() : info.info().name();
		final String kind;
		if (hasAttribute(proc.getAttributes(), ATTR_GENERATED)) {
			kind = "check `" + name + "` that Strata generates";
		} else if (info != null && "lemma".equals(info.info().kind())) {
			kind = "lemma `" + name + "`";
		} else {
			kind = "procedure `" + name + "`";
		}
		final int line = info == null ? -1 : info.info().line();
		return line < 0 ? kind : kind + ", line " + line;
	}

	// ---------------------------------------------------------------- procedures

	private void checkProcedure(final Procedure proc) {
		final boolean hasBody = proc.getBody() != null;
		final ProcedureInfo info = mMap.getProcedures().get(proc.getIdentifier());
		final boolean opaqueBody = info != null && "opaqueBody".equals(info.info().kind());
		if (proc.getSpecification() != null) {
			for (final Specification spec : proc.getSpecification()) {
				if (spec instanceof RequiresSpecification) {
					final RequiresSpecification req = (RequiresSpecification) spec;
					checkRecApplications(req.getFormula());
					if (req.isFree()) {
						checkWitnesses(req.getFormula(), Pol.POS, Role.ASSUMED, "in a `free requires`, which is assumed");
					} else if (hasBody) {
						checkWitnesses(req.getFormula(), Pol.POS, Role.BOTH,
								"in a `requires`, which the calls prove and the body assumes");
					} else {
						checkWitnesses(req.getFormula(), Pol.POS, Role.PROVED, "in a `requires`, which the calls prove");
					}
				} else if (spec instanceof EnsuresSpecification) {
					final EnsuresSpecification ens = (EnsuresSpecification) spec;
					checkRecApplications(ens.getFormula());
					if (ens.isFree()) {
						checkWitnesses(ens.getFormula(), Pol.POS, Role.ASSUMED, "in a `free ensures`, which callers assume");
					} else if (!hasBody) {
						checkWitnesses(ens.getFormula(), Pol.POS, Role.ASSUMED,
								"in an `ensures` of a procedure without a body, which callers assume");
					} else if (opaqueBody) {
						checkWitnesses(ens.getFormula(), Pol.POS, Role.BOTH,
								"in an `ensures` of an `opaque` procedure, which its body proves and callers assume");
					} else {
						checkWitnesses(ens.getFormula(), Pol.POS, Role.PROVED, "in an `ensures`, which the body proves");
					}
				}
			}
		}
		if (hasBody) {
			checkStatements(proc.getBody().getBlock());
		}
	}

	private void checkStatements(final Statement[] statements) {
		for (final Statement s : statements) {
			checkStatement(s);
		}
	}

	private void checkStatement(final Statement s) {
		final LineInfo line = mMap.getLineInfo(s.getLocation().getStartLine());
		final boolean value = line != null && line.value();
		if (s instanceof AssertStatement) {
			final Expression f = ((AssertStatement) s).getFormula();
			checkRecApplications(f);
			if (value) {
				checkWitnesses(f, Pol.BOTH, Role.PROVED, VALUE_PLACE);
			} else {
				checkWitnesses(f, Pol.POS, Role.PROVED, PROVED_PLACE);
			}
		} else if (s instanceof AssumeStatement && hasAttribute(((AssumeStatement) s).getAttributes(), ATTR_COVER)) {
			reject("unsupported: `cover`: it asks whether some execution reaches it with its condition true, and "
					+ "Ultimate checks no such reachability", s);
		} else if (s instanceof AssumeStatement) {
			final Expression f = ((AssumeStatement) s).getFormula();
			checkRecApplications(f);
			if (value) {
				checkWitnesses(f, Pol.BOTH, Role.PROVED, VALUE_PLACE);
			} else if (line == null || !GENERATED_DATATYPE_FACTS.equals(line.generated())) {
				checkWitnesses(f, Pol.POS, Role.ASSUMED, "in an assumption (`assume`)");
			}
		} else if (s instanceof AssignmentStatement) {
			for (final Expression e : ((AssignmentStatement) s).getRhs()) {
				checkRecApplications(e);
				checkWitnesses(e, Pol.BOTH, Role.PROVED, VALUE_PLACE);
			}
		} else if (s instanceof CallStatement) {
			for (final Expression e : ((CallStatement) s).getArguments()) {
				checkRecApplications(e);
				checkWitnesses(e, Pol.BOTH, Role.PROVED, VALUE_PLACE);
			}
		} else if (s instanceof IfStatement) {
			final IfStatement is = (IfStatement) s;
			checkRecApplications(is.getCondition());
			checkWitnesses(is.getCondition(), Pol.BOTH, Role.PROVED, VALUE_PLACE);
			checkStatements(is.getThenPart());
			if (is.getElsePart() != null) {
				checkStatements(is.getElsePart());
			}
		} else if (s instanceof WhileStatement) {
			final WhileStatement ws = (WhileStatement) s;
			checkRecApplications(ws.getCondition());
			checkWitnesses(ws.getCondition(), Pol.BOTH, Role.PROVED, VALUE_PLACE);
			for (final LoopInvariantSpecification inv : ws.getInvariants()) {
				checkRecApplications(inv.getFormula());
				checkWitnesses(inv.getFormula(), Pol.POS, Role.PROVED, PROVED_PLACE);
			}
			checkStatements(ws.getBody());
		}
	}

	// ---------------------------------------------------------------- datatype quantifiers

	/**
	 * Rejects a quantifier over a datatype in {@code e} that has existential force where {@code e} is proved, or
	 * universal force where it is assumed. {@code p} is the polarity of {@code e} in the formula.
	 */
	private void checkWitnesses(final Expression e, final Pol p, final Role role, final String place) {
		if (mDatatypes.isEmpty() || e == null) {
			return;
		}
		if (e instanceof QuantifierExpression) {
			final QuantifierExpression q = (QuantifierExpression) e;
			final ASTType dt = datatypeType(q.getParameters());
			// A datatype term of the bound variables needs a witness as well (plans/strata-datatype-terms.md).
			final Expression term = dt == null ? mTerms.dependentTerm(q) : null;
			if (term != null) {
				checkTermWitness(q, term, p, role, place);
			} else if (dt != null) {
				final boolean all = q.isUniversal();
				final boolean exForce = p == Pol.BOTH || (all ? p == Pol.NEG : p == Pol.POS);
				final boolean allForce = p == Pol.BOTH || (all ? p == Pol.POS : p == Pol.NEG);
				final String kw = all ? "forall" : "exists";
				final String neg = p == Pol.NEG ? "under a negation " : "";
				final String head = "unsupported: `" + kw + "` over `" + typeString(dt) + "` " + neg + place + " (";
				if (exForce && role != Role.ASSUMED) {
					reject(head + "the exporter's datatype facts cover only the terms the program mentions, so a "
							+ "witness that it does not mention is missed, which could give a false UNSAFE)", q);
				}
				if (allForce && role != Role.PROVED) {
					reject(head + "the exporter's datatype facts cover only the terms the program mentions, so an "
							+ "assumption that only an unmentioned value refutes is not seen to be false, and the "
							+ "code after it stays reachable, which could give a false UNSAFE)", q);
				}
			}
			checkWitnesses(q.getSubformula(), p, role, place);
		} else if (e instanceof BinaryExpression) {
			final BinaryExpression b = (BinaryExpression) e;
			switch (b.getOperator()) {
			case LOGICAND:
			case LOGICOR:
				checkWitnesses(b.getLeft(), p, role, place);
				checkWitnesses(b.getRight(), p, role, place);
				break;
			case LOGICIMPLIES:
				checkWitnesses(b.getLeft(), p.flip(), role, place);
				checkWitnesses(b.getRight(), p, role, place);
				break;
			default:
				checkWitnesses(b.getLeft(), Pol.BOTH, role, place);
				checkWitnesses(b.getRight(), Pol.BOTH, role, place);
				break;
			}
		} else if (e instanceof UnaryExpression) {
			final UnaryExpression u = (UnaryExpression) e;
			checkWitnesses(u.getExpr(), u.getOperator() == UnaryExpression.Operator.LOGICNEG ? p.flip() : Pol.BOTH,
					role, place);
		} else if (e instanceof IfThenElseExpression) {
			final IfThenElseExpression ite = (IfThenElseExpression) e;
			checkWitnesses(ite.getCondition(), Pol.BOTH, role, place);
			checkWitnesses(ite.getThenPart(), p, role, place);
			checkWitnesses(ite.getElsePart(), p, role, place);
		} else {
			// Function applications, map accesses and the like: their subformulas count either way.
			for (final BoogieASTNode child : e.getOutgoingNodes()) {
				if (child instanceof Expression) {
					checkWitnesses((Expression) child, Pol.BOTH, role, place);
				}
			}
		}
	}

	/**
	 * Rejects the quantifier {@code q} over types without datatypes, whose body has the datatype term {@code term} of
	 * its variables, where it has existential force and is proved, or universal force and is assumed. The exporter's
	 * facts about {@code term} only guard the body, as those of a datatype variable do.
	 */
	private void checkTermWitness(final QuantifierExpression q, final Expression term, final Pol p, final Role role,
			final String place) {
		final boolean all = q.isUniversal();
		final boolean exForce = p == Pol.BOTH || (all ? p == Pol.NEG : p == Pol.POS);
		final boolean allForce = p == Pol.BOTH || (all ? p == Pol.POS : p == Pol.NEG);
		final String head = "unsupported: `" + (all ? "forall" : "exists") + "` over `"
				+ typeString(q.getParameters()[0].getType()) + "` with the datatype term `" + mTerms.text(term)
				+ "` of its variable " + (p == Pol.NEG ? "under a negation " : "") + place
				+ " (the exporter's datatype facts about such a term only guard the quantifier's body, so ";
		if (exForce && role != Role.ASSUMED) {
			reject(head + "a witness for which the solver cannot derive them is missed, which could give a false "
					+ "UNSAFE)", q);
		}
		if (allForce && role != Role.PROVED) {
			reject(head + "the assumption can hold vacuously where they fail, and the code after it stays reachable, "
					+ "which could give a false UNSAFE)", q);
		}
	}

	/** The first type of the quantified variables that mentions a datatype, or null. */
	private ASTType datatypeType(final VarList[] params) {
		for (final VarList vl : params) {
			if (mentionsDatatype(vl.getType())) {
				return vl.getType();
			}
		}
		return null;
	}

	private boolean mentionsDatatype(final ASTType type) {
		if (type instanceof NamedType) {
			final NamedType nt = (NamedType) type;
			if (mDatatypes.contains(nt.getName())) {
				return true;
			}
			return nt.getTypeArgs() != null && Arrays.stream(nt.getTypeArgs()).anyMatch(this::mentionsDatatype);
		}
		if (type instanceof ArrayType) {
			final ArrayType at = (ArrayType) type;
			return mentionsDatatype(at.getValueType())
					|| Arrays.stream(at.getIndexTypes()).anyMatch(this::mentionsDatatype);
		}
		return false;
	}

	private String typeString(final ASTType type) {
		if (type instanceof NamedType) {
			final NamedType nt = (NamedType) type;
			final String name = strataTypeName(nt.getName());
			if (nt.getTypeArgs() == null || nt.getTypeArgs().length == 0) {
				return name;
			}
			if (ARROW.equals(name) && nt.getTypeArgs().length == 2) {
				return "(" + typeString(nt.getTypeArgs()[0]) + " -> " + typeString(nt.getTypeArgs()[1]) + ")";
			}
			final StringBuilder sb = new StringBuilder("(").append(name);
			for (final ASTType a : nt.getTypeArgs()) {
				sb.append(' ').append(typeString(a));
			}
			return sb.append(')').toString();
		}
		if (type instanceof ArrayType) {
			final ArrayType at = (ArrayType) type;
			final StringBuilder sb = new StringBuilder("(Map");
			for (final ASTType i : at.getIndexTypes()) {
				sb.append(' ').append(typeString(i));
			}
			return sb.append(' ').append(typeString(at.getValueType())).append(')').toString();
		}
		if (type instanceof final PrimitiveType pt) {
			return pt.getName();
		}
		return String.valueOf(type);
	}

	private static String strataTypeName(final String boogieName) {
		return StrataNames.unescape(boogieName);
	}

	// ---------------------------------------------------------------- termination lemmas

	/**
	 * The termination lemma without its hypotheses that are universal quantifiers mentioning a rank function. The
	 * lemma's formula is {@code forall xs :: ... A1 ==> ... ==> Ak ==> P ==> rank(tl) < rank(xs)}, where the
	 * {@code Ai} are Strata's rank axioms.
	 */
	private Procedure dropRankHypotheses(final Procedure proc) {
		if (mRankFunctions.isEmpty()) {
			return proc;
		}
		final Body body = proc.getBody();
		final Statement[] block = body.getBlock().clone();
		for (int i = 0; i < block.length; i++) {
			if (block[i] instanceof AssertStatement) {
				final AssertStatement as = (AssertStatement) block[i];
				final Expression f = dropRankHyps(as.getFormula());
				if (f != as.getFormula()) {
					block[i] = new AssertStatement(as.getLocation(), as.getAttributes(), f);
					// The Check annotation of the assertion, which Ultimate needs for its error location.
					ModelUtils.copyAnnotations(as, block[i]);
				}
			}
		}
		final Body newBody = new Body(body.getLocation(), body.getLocalVars(), block);
		ModelUtils.copyAnnotations(body, newBody);
		final Procedure result = new Procedure(proc.getLocation(), proc.getAttributes(), proc.getIdentifier(),
				proc.getTypeParams(), proc.getInParams(), proc.getOutParams(), proc.getSpecification(), newBody);
		ModelUtils.copyAnnotations(proc, result);
		return result;
	}

	private Expression dropRankHyps(final Expression e) {
		if (e instanceof QuantifierExpression && ((QuantifierExpression) e).isUniversal()) {
			final QuantifierExpression q = (QuantifierExpression) e;
			final Expression sub = dropRankHyps(q.getSubformula());
			return sub == q.getSubformula() ? q
					: new QuantifierExpression(q.getLocation(), q.isUniversal(), q.getTypeParams(), q.getParameters(),
							q.getAttributes(), sub);
		}
		if (e instanceof BinaryExpression && ((BinaryExpression) e).getOperator() == BinaryExpression.Operator.LOGICIMPLIES) {
			final BinaryExpression b = (BinaryExpression) e;
			final Expression right = dropRankHyps(b.getRight());
			if (b.getLeft() instanceof QuantifierExpression && ((QuantifierExpression) b.getLeft()).isUniversal()
					&& mentionsRank(b.getLeft())) {
				return right;
			}
			return right == b.getRight() ? b
					: new BinaryExpression(b.getLocation(), b.getOperator(), b.getLeft(), right);
		}
		return e;
	}

	private boolean mentionsRank(final Expression e) {
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				if (mRankFunctions.contains(app.getIdentifier())) {
					found[0] = true;
				}
				return !found[0];
			}
		});
		return found[0];
	}

	// ---------------------------------------------------------------- helpers

	private void reject(final String message, final BoogieASTNode node) {
		final Rejection rejection = new Rejection(message, mMap.getLocation(node.getLocation().getStartLine()));
		if (mDiverted != null) {
			mDiverted.add(rejection);
		} else {
			mRejections.add(rejection);
		}
	}

	private String strataName(final String boogieName) {
		final NameInfo info = mMap.getGlobals().get(boogieName);
		return info == null ? boogieName : info.name();
	}

	private static int parameterCount(final VarList[] params) {
		int n = 0;
		for (final VarList vl : params) {
			n += vl.getIdentifiers().length;
		}
		return n;
	}

	static boolean hasAttribute(final Attribute[] attrs, final String name) {
		if (attrs == null) {
			return false;
		}
		for (final Attribute a : attrs) {
			if (a instanceof NamedAttribute && name.equals(((NamedAttribute) a).getName())) {
				return true;
			}
		}
		return false;
	}

	/** The first string value of the named attribute; "" if it has none; null if there is no such attribute. */
	static String attributeString(final Attribute[] attrs, final String name) {
		if (attrs == null) {
			return null;
		}
		for (final Attribute a : attrs) {
			if (a instanceof NamedAttribute && name.equals(((NamedAttribute) a).getName())) {
				final Expression[] values = ((NamedAttribute) a).getValues();
				if (values.length > 0 && values[0] instanceof StringLiteral) {
					return ((StringLiteral) values[0]).getValue();
				}
				return "";
			}
		}
		return null;
	}
}
