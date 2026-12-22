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

import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.regex.Pattern;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayAccessExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BooleanLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ConstDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfThenElseExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IntegerLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Trigger;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogiePrettyPrinter;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;

/**
 * Datatype terms that the exporter's datatype facts do not cover exactly (plans/strata-datatype-terms.md).
 *
 * The exporter states what a datatype means only for the terms a program mentions (exporter README, "Datatype
 * facts"). The facts of a term that mentions a bound variable guard the quantifier's body ({@code forall x :: F ==> B},
 * {@code exists x :: F && B}); in Ultimate the datatype functions are uninterpreted, so a model may make the guard
 * false, and a quantifier with existential force where it is proved, or with universal force where it is assumed, can
 * give a false UNSAFE. The terms of a lambda's body get no facts at all, and neither do applications of function-typed
 * values.
 *
 * This class
 * <ul>
 * <li>{@link #simplify}: makes such formulas exact where it can. It evaluates testers, selectors and tags of
 * constructor terms, the exporter's size facts of constructor terms, and equalities with constructor terms, which all
 * hold in Strata's semantics (term algebra). This is done per quantifier, on the terms that mention its variables, and
 * kept only if afterwards no datatype term depends on them, so that no fact a remaining term needs is lost; likewise per
 * function body (its parameters) and per lambda body (all terms);</li>
 * <li>{@link #dependentTerm}: finds, for {@link StrataSupportChecker}'s witness rule, a datatype term that depends on
 * the variables of a quantifier;</li>
 * <li>{@link #lambdaBodyTerm} and {@link #functionTypesWithDatatypeResult}: find the terms of lambda bodies and of
 * function applications that get no facts.</li>
 * </ul>
 */
public final class StrataDatatypeTerms {

	public static final String ATTR_TESTER = "strata_tester";
	public static final String ATTR_SELECTOR = "strata_selector";
	private static final String TAG_SUFFIX = "$tag";
	private static final String SIZE_SUFFIX = "$size";
	private static final Pattern BOUND_SUFFIX = Pattern.compile("\\$q[0-9]+$");

	/** A constructor: its datatype, index (the value of {@code D$tag}), field types, tester and selectors. */
	private record Constructor(String name, String datatype, int index, List<ASTType> fieldTypes, String tester,
			List<String> selectors) {
	}

	/** What a tester, selector or tag computes on a constructor term. */
	private record Accessor(String datatype, int constructor, int field) {
		static final int TESTER = -1;
		static final int TAG = -2;
	}

	/** A constructor term: a nullary constructor, or a constructor applied to arguments. */
	private record Constructed(Constructor constructor, Expression[] args) {
	}

	/** The result of {@link #simplify}. */
	public record Result(Unit unit, int exactFormulas) {
	}

	/** Something that gets no datatype facts: the message and the node to locate it. */
	public record Finding(String message, BoogieASTNode node) {
	}

	private final StrataSourceMap mMap;
	private final Set<String> mDatatypes = new HashSet<>();
	private final Map<String, ASTType> mSynonyms = new HashMap<>();
	/** Constructors (nullary ones too) by name. */
	private final Map<String, Constructor> mConstructors = new HashMap<>();
	private final Map<String, Accessor> mAccessors = new HashMap<>();
	/** The size function of each recursive datatype. */
	private final Map<String, String> mSizeFunctions = new HashMap<>();
	/** Constructors with arguments, testers, selectors, tags and sizes. */
	private final Set<String> mDatatypeFunctions = new HashSet<>();
	private final Map<String, FunctionDeclaration> mFunctions = new HashMap<>();
	/** Global constants and variables. */
	private final Map<String, ASTType> mGlobals = new HashMap<>();
	private String mArrow;

	/** The bodies of functions; updated as they are simplified. */
	private final Map<String, Expression> mBodies = new LinkedHashMap<>();
	private final Set<String> mSimplifiedBodies = new HashSet<>();
	private final Set<String> mSimplifying = new HashSet<>();
	private final Map<String, Boolean> mBodyDependsOnParameters = new HashMap<>();
	private final Map<String, Boolean> mBodyHasDatatypeTerm = new HashMap<>();
	private final boolean mSimplifyBodies;
	private int mExact;

	private StrataDatatypeTerms(final StrataSourceMap map, final boolean simplifyBodies) {
		mMap = map;
		mSimplifyBodies = simplifyBodies;
	}

	/**
	 * @return {@code unit} with the datatype operations on constructor terms evaluated where that makes a quantifier,
	 *         function body or lambda body exact; the same object if nothing changed
	 * @throws StrataExporterException
	 *             if the declarations of a datatype do not have the exporter's form
	 */
	public static Result simplify(final Unit unit, final StrataSourceMap map) {
		final StrataDatatypeTerms terms = new StrataDatatypeTerms(map, true);
		terms.collect(unit);
		if (terms.mDatatypes.isEmpty()) {
			return new Result(unit, 0);
		}
		final Unit result = terms.simplifyUnit(unit);
		return new Result(result, terms.mExact);
	}

	/**
	 * @return the datatype terms of {@code unit}, for {@link StrataSupportChecker}
	 * @throws StrataExporterException
	 *             if the declarations of a datatype do not have the exporter's form
	 */
	public static StrataDatatypeTerms analyze(final Unit unit, final StrataSourceMap map) {
		final StrataDatatypeTerms terms = new StrataDatatypeTerms(map, false);
		terms.collect(unit);
		return terms;
	}

	// ---------------------------------------------------------------- the datatypes

	private void collect(final Unit unit) {
		final Map<String, List<Declaration>> constructorDecls = new LinkedHashMap<>();
		final Map<String, List<FunctionDeclaration>> testers = new HashMap<>();
		final Map<String, List<FunctionDeclaration>> selectors = new HashMap<>();
		final Set<String> polymorphic = new HashSet<>();
		for (final Declaration d : unit.getDeclarations()) {
			final Attribute[] attrs = d.getAttributes();
			if (d instanceof final TypeDeclaration td) {
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_DATATYPE)) {
					mDatatypes.add(td.getIdentifier());
					if (td.getTypeParams().length > 0) {
						polymorphic.add(td.getIdentifier());
					}
				} else if (StrataSupportChecker.ARROW
						.equals(StrataSupportChecker.attributeString(attrs, StrataSupportChecker.ATTR_TYPE))) {
					mArrow = td.getIdentifier();
				} else if (td.getSynonym() != null && td.getTypeParams().length == 0) {
					mSynonyms.put(td.getIdentifier(), td.getSynonym());
				}
			} else if (d instanceof final ConstDeclaration cd) {
				for (final String id : cd.getVarList().getIdentifiers()) {
					mGlobals.put(id, cd.getVarList().getType());
				}
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_CONSTRUCTOR)
						&& cd.getVarList().getType() instanceof final NamedType nt) {
					constructorDecls.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(cd);
				}
			} else if (d instanceof final VariableDeclaration vd) {
				for (final VarList vl : vd.getVariables()) {
					for (final String id : vl.getIdentifiers()) {
						mGlobals.put(id, vl.getType());
					}
				}
			} else if (d instanceof final FunctionDeclaration f) {
				mFunctions.put(f.getIdentifier(), f);
				if (f.getBody() != null) {
					mBodies.put(f.getIdentifier(), f.getBody());
				}
				final boolean ctor = StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_CONSTRUCTOR);
				final boolean tester = StrataSupportChecker.hasAttribute(attrs, ATTR_TESTER);
				final boolean selector = StrataSupportChecker.hasAttribute(attrs, ATTR_SELECTOR);
				if (ctor || tester || selector
						|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_RANK)) {
					mDatatypeFunctions.add(f.getIdentifier());
				}
				if (ctor && f.getOutParam().getType() instanceof final NamedType nt) {
					constructorDecls.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(f);
				} else if ((tester || selector) && f.getInParams().length == 1
						&& f.getInParams()[0].getType() instanceof final NamedType nt) {
					(tester ? testers : selectors).computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(f);
				}
			}
		}
		for (final String dt : mDatatypes) {
			if (mFunctions.containsKey(dt + TAG_SUFFIX)) {
				mDatatypeFunctions.add(dt + TAG_SUFFIX);
			}
			if (mFunctions.containsKey(dt + SIZE_SUFFIX)) {
				mDatatypeFunctions.add(dt + SIZE_SUFFIX);
				mSizeFunctions.put(dt, dt + SIZE_SUFFIX);
			}
			if (!polymorphic.contains(dt)) {
				register(dt, constructorDecls.getOrDefault(dt, List.of()), testers.getOrDefault(dt, List.of()),
						selectors.getOrDefault(dt, List.of()));
			}
		}
	}

	/**
	 * Registers the constructors, testers, selectors and the tag of the datatype {@code dt}. Testers and selectors are
	 * matched to constructors and fields by their Strata names, {@code D..isC} and {@code D..f}.
	 */
	private void register(final String dt, final List<Declaration> ctorDecls, final List<FunctionDeclaration> testers,
			final List<FunctionDeclaration> selectors) {
		if (ctorDecls.isEmpty()) {
			throw malformed(dt, "it has no constructor");
		}
		final List<String> names = new ArrayList<>();
		final List<List<String>> fields = new ArrayList<>();
		final List<List<ASTType>> fieldTypes = new ArrayList<>();
		for (final Declaration d : ctorDecls) {
			if (d instanceof final ConstDeclaration cd) {
				for (final String id : cd.getVarList().getIdentifiers()) {
					names.add(id);
					fields.add(List.of());
					fieldTypes.add(List.of());
				}
			} else {
				final FunctionDeclaration f = (FunctionDeclaration) d;
				final List<String> fs = new ArrayList<>();
				final List<ASTType> ts = new ArrayList<>();
				for (final VarList vl : f.getInParams()) {
					for (final String id : vl.getIdentifiers()) {
						fs.add(id);
						ts.add(vl.getType());
					}
				}
				names.add(f.getIdentifier());
				fields.add(fs);
				fieldTypes.add(ts);
			}
		}
		final Map<String, String> testerNames = strataNames(testers);
		final Map<String, String> selectorNames = strataNames(selectors);
		final String prefix = datatypePrefix(dt, names.get(0), testerNames);
		for (int i = 0; i < names.size(); i++) {
			final String tester = testerNames.get(prefix + "..is" + strataName(names.get(i)));
			if (tester == null) {
				throw malformed(dt, "no tester for the constructor " + names.get(i));
			}
			final List<String> sels = new ArrayList<>();
			for (final String field : fields.get(i)) {
				final String sel = selectorNames.get(prefix + ".." + StrataNames.decode(field));
				if (sel == null) {
					throw malformed(dt, "no selector for the field " + field + " of the constructor " + names.get(i));
				}
				sels.add(sel);
			}
			final Constructor c = new Constructor(names.get(i), dt, i, fieldTypes.get(i), tester, sels);
			mConstructors.put(c.name(), c);
			mAccessors.put(tester, new Accessor(dt, i, Accessor.TESTER));
			for (int j = 0; j < sels.size(); j++) {
				mAccessors.put(sels.get(j), new Accessor(dt, i, j));
			}
		}
		if (testerNames.size() != names.size()) {
			throw malformed(dt, testerNames.size() + " testers for " + names.size() + " constructors");
		}
		if (names.size() > 1) {
			if (!mFunctions.containsKey(dt + TAG_SUFFIX)) {
				throw malformed(dt, "no function " + dt + TAG_SUFFIX + " for its " + names.size() + " constructors");
			}
			mAccessors.put(dt + TAG_SUFFIX, new Accessor(dt, -1, Accessor.TAG));
		}
	}

	/** The Strata name of each function, mapped to its Boogie name. */
	private Map<String, String> strataNames(final List<FunctionDeclaration> functions) {
		final Map<String, String> result = new HashMap<>();
		for (final FunctionDeclaration f : functions) {
			result.put(strataName(f.getIdentifier()), f.getIdentifier());
		}
		return result;
	}

	/** The Strata name of a global Boogie name: from the source map, or by undoing the exporter's renaming. */
	private String strataName(final String boogieName) {
		final NameInfo info = mMap.getGlobals().get(boogieName);
		return info == null ? StrataNames.decode(boogieName) : info.name();
	}

	/** {@code D} in the Strata names {@code D..isC} of the testers of the datatype {@code dt}. */
	private String datatypePrefix(final String dt, final String firstConstructor, final Map<String, String> testers) {
		final String suffix = "..is" + strataName(firstConstructor);
		for (final String tester : testers.keySet()) {
			if (tester.endsWith(suffix)) {
				return tester.substring(0, tester.length() - suffix.length());
			}
		}
		throw malformed(dt, "no tester for the constructor " + firstConstructor);
	}

	private static StrataExporterException malformed(final String datatype, final String why) {
		return new StrataExporterException("The datatype " + datatype + " written by the Strata to Boogie exporter "
				+ "does not have the expected form: " + why);
	}

	private ASTType resolve(final ASTType t) {
		ASTType r = t;
		final Set<String> seen = new HashSet<>();
		while (r instanceof final NamedType nt && mSynonyms.containsKey(nt.getName()) && seen.add(nt.getName())) {
			r = mSynonyms.get(nt.getName());
		}
		return r;
	}

	/** Whether {@code t} has a datatype in it (also through type synonyms, map types and type arguments). */
	boolean mentionsDatatype(final ASTType t) {
		return mentionsDatatype(t, new HashSet<>());
	}

	private boolean mentionsDatatype(final ASTType type, final Set<String> seen) {
		final ASTType t = type;
		if (t instanceof final NamedType nt) {
			if (mDatatypes.contains(nt.getName())) {
				return true;
			}
			if (nt.getTypeArgs() != null
					&& Arrays.stream(nt.getTypeArgs()).anyMatch(a -> mentionsDatatype(a, seen))) {
				return true;
			}
			return mSynonyms.containsKey(nt.getName()) && seen.add(nt.getName())
					&& mentionsDatatype(mSynonyms.get(nt.getName()), seen);
		}
		if (t instanceof final ArrayType at) {
			return mentionsDatatype(at.getValueType(), seen)
					|| Arrays.stream(at.getIndexTypes()).anyMatch(i -> mentionsDatatype(i, seen));
		}
		return false;
	}

	/** {@code t} is a datatype whose constructors are all nullary (an enumeration). */
	private boolean isEnum(final ASTType type) {
		final ASTType t = resolve(type);
		if (!(t instanceof final NamedType nt) || !mDatatypes.contains(nt.getName())) {
			return false;
		}
		boolean any = false;
		for (final Constructor c : mConstructors.values()) {
			if (c.datatype().equals(nt.getName())) {
				any = true;
				if (!c.fieldTypes().isEmpty()) {
					return false;
				}
			}
		}
		return any;
	}

	private boolean isNullaryConstructor(final Expression e) {
		return e instanceof final IdentifierExpression id && mConstructors.containsKey(id.getIdentifier())
				&& mConstructors.get(id.getIdentifier()).fieldTypes().isEmpty()
				&& !mFunctions.containsKey(id.getIdentifier());
	}

	private Constructed constructed(final Expression e) {
		if (isNullaryConstructor(e)) {
			return new Constructed(mConstructors.get(((IdentifierExpression) e).getIdentifier()), new Expression[0]);
		}
		if (e instanceof final FunctionApplication app && mConstructors.containsKey(app.getIdentifier())
				&& mFunctions.containsKey(app.getIdentifier())) {
			final Constructor c = mConstructors.get(app.getIdentifier());
			if (c.fieldTypes().size() == app.getArguments().length) {
				return new Constructed(c, app.getArguments());
			}
		}
		return null;
	}

	// ---------------------------------------------------------------- simplification of the unit

	private Unit simplifyUnit(final Unit unit) {
		for (final String f : new ArrayList<>(mBodies.keySet())) {
			simplifiedBody(f);
		}
		final Pass pass = new Pass();
		final Declaration[] decls = unit.getDeclarations();
		final Declaration[] result = new Declaration[decls.length];
		boolean changed = false;
		for (int i = 0; i < decls.length; i++) {
			result[i] = declaration(pass, decls[i]);
			changed |= result[i] != decls[i];
		}
		if (!changed) {
			return unit;
		}
		final Unit u = new Unit(unit.getLocation(), result);
		ModelUtils.copyAnnotations(unit, u);
		return u;
	}

	private Declaration declaration(final Pass pass, final Declaration d) {
		final Attribute[] attrs = d.getAttributes();
		if (d instanceof final FunctionDeclaration f && f.getBody() != null) {
			final Expression body = mBodies.get(f.getIdentifier());
			if (body == f.getBody()) {
				return d;
			}
			final FunctionDeclaration nf = new FunctionDeclaration(f.getLocation(), f.getAttributes(),
					f.getIdentifier(), f.getTypeParams(), f.getInParams(), f.getOutParam(), body);
			ModelUtils.copyAnnotations(f, nf);
			return nf;
		}
		if (d instanceof final Axiom ax && StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_LAMBDA_DEF)) {
			return lambdaDefinition(pass, ax);
		}
		if (d instanceof Axiom && StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_REC_DEF)
				|| d instanceof Procedure && StrataSupportChecker.hasAttribute(attrs,
						StrataSupportChecker.ATTR_TERMINATION)) {
			// Dropped by the checker, or read by it in the exporter's form.
			return d;
		}
		final Declaration result = pass.declaration(d);
		if (result != d) {
			ModelUtils.copyAnnotations(d, result);
		}
		return result;
	}

	/**
	 * The definition of a lambda with its body simplified: all of its terms, since none has facts. The definition's
	 * own quantifier and form stay, for {@link StrataLambdaEncoder}.
	 */
	private Declaration lambdaDefinition(final Pass pass, final Axiom ax) {
		final StrataLambdaEncoder.LambdaDefinition def = StrataLambdaEncoder.LambdaDefinition.of(ax);
		final QuantifierExpression q = (QuantifierExpression) ax.getFormula();
		final BinaryExpression eq = (BinaryExpression) q.getSubformula();
		final Expression inner = pass.processExpression(def.body());
		final Map<String, ASTType> env = parameters(def.parameters().toArray(new VarList[0]));
		Expression body = inner;
		if (anyDatatypeTerm(inner, def.argument(), env) != null) {
			final Expression s = new Simplifier(null).apply(inner);
			if (anyDatatypeTerm(s, def.argument(), env) == null) {
				mExact++;
				body = s;
			}
		}
		if (body == def.body()) {
			return ax;
		}
		final BinaryExpression neq = annotated(eq, new BinaryExpression(eq.getLocation(), eq.getOperator(),
				eq.getLeft(), body));
		final QuantifierExpression nq = annotated(q, new QuantifierExpression(q.getLocation(), q.isUniversal(),
				q.getTypeParams(), q.getParameters(), q.getAttributes(), neq));
		final Axiom result = new Axiom(ax.getLocation(), ax.getAttributes(), nq);
		ModelUtils.copyAnnotations(ax, result);
		return result;
	}

	/** The body of the function {@code f}, simplified first (in simplify mode). */
	private Expression simplifiedBody(final String f) {
		final Expression body = mBodies.get(f);
		if (body == null || !mSimplifyBodies || mSimplifiedBodies.contains(f)) {
			return body;
		}
		if (!mSimplifying.add(f)) {
			throw new StrataExporterException("The function " + f + " written by the Strata to Boogie exporter has a "
					+ "body that applies itself");
		}
		final FunctionDeclaration decl = mFunctions.get(f);
		final Expression inner = new Pass().processExpression(body);
		final Map<String, ASTType> params = parameters(decl.getInParams());
		final Expression exact = exact(inner, params.keySet(), params);
		mBodies.put(f, exact == null ? inner : exact);
		mSimplifying.remove(f);
		mSimplifiedBodies.add(f);
		return mBodies.get(f);
	}

	private static Map<String, ASTType> parameters(final VarList[] vls) {
		final Map<String, ASTType> result = new LinkedHashMap<>();
		for (final VarList vl : vls) {
			for (final String id : vl.getIdentifiers()) {
				result.put(id, vl.getType());
			}
		}
		return result;
	}

	/**
	 * {@code e} simplified on the constructor terms that mention a variable of {@code vars}, if {@code e} has a
	 * datatype term that depends on {@code vars} and the result has none; null otherwise. Formulas without such a term
	 * are left as they are.
	 */
	private Expression exact(final Expression e, final Set<String> vars, final Map<String, ASTType> types) {
		if (dependentTerm(e, vars, types) == null) {
			return null;
		}
		final Expression s = new Simplifier(vars).apply(e);
		if (dependentTerm(s, vars, types) != null) {
			return null;
		}
		mExact++;
		return s;
	}

	/**
	 * Processes every quantifier, innermost first: its body is simplified on the terms of its variables, if that makes
	 * it exact. Attributes (triggers among them) are left as they are; a quantifier whose body changes loses its
	 * triggers.
	 */
	private final class Pass extends BoogieTransformer {

		Declaration declaration(final Declaration d) {
			return processDeclaration(d);
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			if (!(expr instanceof final QuantifierExpression q)) {
				return super.processExpression(expr);
			}
			final Expression sub = processExpression(q.getSubformula());
			if (q.getTypeParams().length == 0) {
				final Map<String, ASTType> vars = parameters(q.getParameters());
				if (vars.values().stream().noneMatch(StrataDatatypeTerms.this::mentionsDatatype)) {
					final Expression exact = exact(sub, vars.keySet(), vars);
					if (exact != null) {
						if (exact instanceof BooleanLiteral) {
							// Boogie's types are not empty.
							return annotated(q, exact);
						}
						return withBody(q, exact, true);
					}
				}
			}
			return sub == q.getSubformula() ? q : withBody(q, sub, false);
		}

		@Override
		protected <T extends Attribute> T processAttribute(final T attr) {
			return attr;
		}
	}

	private static QuantifierExpression withBody(final QuantifierExpression q, final Expression body,
			final boolean dropTriggers) {
		Attribute[] attrs = q.getAttributes();
		if (dropTriggers && attrs != null) {
			attrs = Arrays.stream(attrs).filter(a -> !(a instanceof Trigger)).toArray(Attribute[]::new);
		}
		return annotated(q, new QuantifierExpression(q.getLocation(), q.isUniversal(), q.getTypeParams(),
				q.getParameters(), attrs, body));
	}

	/**
	 * Evaluates testers, selectors and tags of constructor terms, the exporter's size facts about constructor terms,
	 * and equalities with constructor terms, for the constructor terms that mention a variable of {@code mVars} (all,
	 * if null); and literals. Each rewrite holds in Strata's semantics.
	 */
	private final class Simplifier extends BoogieTransformer {
		private final Set<String> mVars;

		Simplifier(final Set<String> vars) {
			mVars = vars;
		}

		Expression apply(final Expression e) {
			return processExpression(e);
		}

		private boolean target(final Expression e) {
			return mVars == null || mentions(e, mVars);
		}

		@Override
		protected <T extends Attribute> T processAttribute(final T attr) {
			return attr;
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			if (expr instanceof final QuantifierExpression q) {
				final Expression sub = processExpression(q.getSubformula());
				if (sub instanceof BooleanLiteral) {
					return annotated(q, sub);
				}
				return sub == q.getSubformula() ? q : withBody(q, sub, true);
			}
			final Expression e = super.processExpression(expr);
			if (e instanceof final FunctionApplication app && app.getArguments().length == 1
					&& mAccessors.containsKey(app.getIdentifier())) {
				return accessor(app, mAccessors.get(app.getIdentifier()));
			}
			if (e instanceof final BinaryExpression b) {
				return binary(b);
			}
			if (e instanceof final UnaryExpression u && u.getOperator() == UnaryExpression.Operator.LOGICNEG
					&& u.getExpr() instanceof final BooleanLiteral l) {
				return bool(e, !l.getValue());
			}
			if (e instanceof final IfThenElseExpression ite && ite.getCondition() instanceof final BooleanLiteral l) {
				return l.getValue() ? ite.getThenPart() : ite.getElsePart();
			}
			return e;
		}

		private Expression accessor(final FunctionApplication app, final Accessor acc) {
			final Expression arg = app.getArguments()[0];
			final Constructed c = constructed(arg);
			if (c == null || !c.constructor().datatype().equals(acc.datatype()) || !target(arg)) {
				return app;
			}
			if (acc.field() == Accessor.TAG) {
				return annotated(app,
						new IntegerLiteral(app.getLocation(), Integer.toString(c.constructor().index())));
			}
			if (acc.field() == Accessor.TESTER) {
				return bool(app, c.constructor().index() == acc.constructor());
			}
			// A selector of another constructor has an arbitrary value (SMT-LIB), so it stays.
			return c.constructor().index() == acc.constructor() ? c.args()[acc.field()] : app;
		}

		private Expression binary(final BinaryExpression b) {
			final Expression l = b.getLeft();
			final Expression r = b.getRight();
			switch (b.getOperator()) {
			case COMPEQ:
			case COMPNEQ: {
				final Expression eq = equality(b, l, r);
				if (eq == null) {
					return b;
				}
				return b.getOperator() == BinaryExpression.Operator.COMPEQ ? eq : not(b, eq);
			}
			case COMPGEQ:
			case COMPGT:
			case COMPLEQ:
			case COMPLT: {
				final Expression lit = compareLiterals(b);
				return lit != null ? lit : sizeFact(b);
			}
			case LOGICAND:
				if (l instanceof final BooleanLiteral bl) {
					return bl.getValue() ? r : l;
				}
				if (r instanceof final BooleanLiteral br) {
					return br.getValue() ? l : r;
				}
				return b;
			case LOGICOR:
				if (l instanceof final BooleanLiteral bl) {
					return bl.getValue() ? l : r;
				}
				if (r instanceof final BooleanLiteral br) {
					return br.getValue() ? r : l;
				}
				return b;
			case LOGICIFF:
				if (l instanceof final BooleanLiteral bl) {
					return bl.getValue() ? r : not(b, r);
				}
				if (r instanceof final BooleanLiteral br) {
					return br.getValue() ? l : not(b, l);
				}
				return b;
			case LOGICIMPLIES:
				if (l instanceof final BooleanLiteral bl) {
					return bl.getValue() ? r : bool(b, true);
				}
				if (r instanceof final BooleanLiteral br && br.getValue()) {
					return r;
				}
				return b;
			default:
				return b;
			}
		}

		/** {@code l == r} decided, or reduced to the fields; null if neither. */
		private Expression equality(final BinaryExpression b, final Expression l, final Expression r) {
			if (BoogiePrettyPrinter.print(l).equals(BoogiePrettyPrinter.print(r))) {
				return bool(b, true);
			}
			final IntegerLiteral il = l instanceof final IntegerLiteral x ? x : null;
			if (il != null && r instanceof final IntegerLiteral ir) {
				return bool(b, new BigInteger(il.getValue()).equals(new BigInteger(ir.getValue())));
			}
			if (l instanceof final BooleanLiteral bl && r instanceof final BooleanLiteral br) {
				return bool(b, bl.getValue() == br.getValue());
			}
			final Constructed cl = constructed(l);
			final Constructed cr = constructed(r);
			if (!target(l) && !target(r) || cl == null && cr == null) {
				return null;
			}
			if (cl != null && cr == null) {
				return target(l) ? fields(b, cl, r) : null;
			}
			if (cr != null && cl == null) {
				return target(r) ? fields(b, cr, l) : null;
			}
			if (!cl.constructor().datatype().equals(cr.constructor().datatype())) {
				return null;
			}
			if (cl.constructor().index() != cr.constructor().index()) {
				return bool(b, false);
			}
			Expression result = bool(b, true);
			for (int j = 0; j < cl.args().length; j++) {
				final BinaryExpression eq = new BinaryExpression(b.getLocation(), BinaryExpression.Operator.COMPEQ,
						cl.args()[j], cr.args()[j]);
				result = binary(new BinaryExpression(b.getLocation(), BinaryExpression.Operator.LOGICAND, result,
						binary(eq)));
			}
			return result;
		}

		/**
		 * {@code C(a) == t} as {@code isC(t) && sel_1(t) == a_1 && ...}, or null. Only if no field of {@code C} has a
		 * datatype type other than an enum: the facts of {@code t} cover its fields of finite types only. Not for a
		 * nullary {@code C}, whose equality the facts of {@code t} decide.
		 */
		private Expression fields(final BinaryExpression b, final Constructed c, final Expression t) {
			final Constructor ctor = c.constructor();
			if (c.args().length == 0) {
				return null;
			}
			for (final ASTType ft : ctor.fieldTypes()) {
				if (mentionsDatatype(ft) && !isEnum(ft)) {
					return null;
				}
			}
			Expression result = new FunctionApplication(b.getLocation(), ctor.tester(), new Expression[] { t });
			for (int j = 0; j < c.args().length; j++) {
				result = new BinaryExpression(b.getLocation(), BinaryExpression.Operator.LOGICAND, result,
						new BinaryExpression(b.getLocation(), BinaryExpression.Operator.COMPEQ,
								new FunctionApplication(b.getLocation(), ctor.selectors().get(j),
										new Expression[] { t }),
								c.args()[j]));
			}
			return result;
		}

		private Expression compareLiterals(final BinaryExpression b) {
			if (!(b.getLeft() instanceof final IntegerLiteral l) || !(b.getRight() instanceof final IntegerLiteral r)) {
				return null;
			}
			final int cmp = new BigInteger(l.getValue()).compareTo(new BigInteger(r.getValue()));
			return switch (b.getOperator()) {
			case COMPGEQ -> bool(b, cmp >= 0);
			case COMPGT -> bool(b, cmp > 0);
			case COMPLEQ -> bool(b, cmp <= 0);
			case COMPLT -> bool(b, cmp < 0);
			default -> null;
			};
		}

		/**
		 * The exporter's size facts about a constructor term {@code C(a)} of a recursive datatype {@code D}, which hold
		 * because {@code D$size} is the height: {@code D$size(C(a)) >= 0}, {@code D$size(C(a)) >= 1} if {@code C} has
		 * a field of type {@code D}, and {@code D$size(C(a)) > D$size(a_j)} for a field {@code j} of type {@code D}.
		 * Fields of other types of a mutual block are not evaluated, since the block is not known here.
		 */
		private Expression sizeFact(final BinaryExpression b) {
			if (!(b.getLeft() instanceof final FunctionApplication size) || size.getArguments().length != 1) {
				return b;
			}
			final Constructed c = constructed(size.getArguments()[0]);
			if (c == null || !target(size.getArguments()[0])) {
				return b;
			}
			final String dt = c.constructor().datatype();
			if (!size.getIdentifier().equals(mSizeFunctions.get(dt))) {
				return b;
			}
			if (b.getRight() instanceof final IntegerLiteral lit && b.getOperator() == BinaryExpression.Operator.COMPGEQ) {
				final BigInteger bound = new BigInteger(lit.getValue());
				if (bound.signum() <= 0) {
					return bool(b, true);
				}
				if (bound.equals(BigInteger.ONE) && c.constructor().fieldTypes().stream().anyMatch(t -> isType(t, dt))) {
					return bool(b, true);
				}
				return b;
			}
			if (b.getOperator() == BinaryExpression.Operator.COMPGT
					&& b.getRight() instanceof final FunctionApplication fieldSize
					&& fieldSize.getIdentifier().equals(size.getIdentifier()) && fieldSize.getArguments().length == 1) {
				final String field = BoogiePrettyPrinter.print(fieldSize.getArguments()[0]);
				for (int j = 0; j < c.args().length; j++) {
					if (isType(c.constructor().fieldTypes().get(j), dt)
							&& BoogiePrettyPrinter.print(c.args()[j]).equals(field)) {
						return bool(b, true);
					}
				}
			}
			return b;
		}

		private Expression not(final Expression old, final Expression e) {
			if (e instanceof final BooleanLiteral l) {
				return bool(old, !l.getValue());
			}
			return annotated(old, new UnaryExpression(old.getLocation(), UnaryExpression.Operator.LOGICNEG, e));
		}
	}

	private boolean isType(final ASTType t, final String datatype) {
		return resolve(t) instanceof final NamedType nt && nt.getName().equals(datatype)
				&& (nt.getTypeArgs() == null || nt.getTypeArgs().length == 0);
	}

	// ---------------------------------------------------------------- datatype terms of variables

	/**
	 * A datatype term in the body of {@code q} (with the exporter's guard) that depends on the variables of {@code q},
	 * or null. See {@link #dependentTerm(Expression, Set, Map)}.
	 */
	public Expression dependentTerm(final QuantifierExpression q) {
		if (mDatatypes.isEmpty()) {
			return null;
		}
		final Map<String, ASTType> vars = parameters(q.getParameters());
		return dependentTerm(q.getSubformula(), vars.keySet(), vars);
	}

	/**
	 * A datatype term in {@code e} that mentions a variable of {@code vars}, or null: an application of a constructor,
	 * tester, selector, tag or size; an equality with a nullary constructor (the fact of an enumeration); an
	 * application of a function whose result type has a datatype, or of a function with a body that has such a term of
	 * its parameters (Ultimate expands the body); a variable of {@code vars} whose type has a datatype. The exporter
	 * writes facts for each datatype term it prints, so every such term also shows in the guard of its quantifier.
	 */
	private Expression dependentTerm(final Expression e, final Set<String> vars, final Map<String, ASTType> types) {
		final Expression[] found = { null };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final IdentifierExpression id) {
				if (vars.contains(id.getIdentifier()) && types.get(id.getIdentifier()) != null
						&& mentionsDatatype(types.get(id.getIdentifier()))) {
					found[0] = id;
				}
				return found[0] == null;
			}

			@Override
			public boolean visit(final FunctionApplication app) {
				if (found[0] == null && mentions(app, vars) && (mDatatypeFunctions.contains(app.getIdentifier())
						|| resultIsDatatype(app.getIdentifier()) || bodyDependsOnParameters(app.getIdentifier()))) {
					// The innermost such term, for the message: the user's term rather than the exporter's fact.
					found[0] = app;
					for (final Expression arg : app.getArguments()) {
						final Expression inner = dependentTerm(arg, vars, types);
						if (inner != null) {
							found[0] = inner;
							break;
						}
					}
					if (found[0] == app && app.getArguments().length == 1 && !mConstructors.containsKey(app.getIdentifier())
							&& mDatatypeFunctions.contains(app.getIdentifier())) {
						// The argument of a tester, selector, tag or size is the datatype term (a map value, say).
						found[0] = app.getArguments()[0];
					}
				}
				return found[0] == null;
			}

			@Override
			public boolean visit(final BinaryExpression b) {
				if (found[0] == null) {
					found[0] = enumSide(b, vars);
				}
				return found[0] == null;
			}
		});
		return found[0];
	}

	/** The side of {@code b}, an equality with a nullary constructor, that mentions {@code vars} (any, if null). */
	private Expression enumSide(final BinaryExpression b, final Set<String> vars) {
		if (b.getOperator() != BinaryExpression.Operator.COMPEQ && b.getOperator() != BinaryExpression.Operator.COMPNEQ) {
			return null;
		}
		if (isNullaryConstructor(b.getLeft()) && !isNullaryConstructor(b.getRight())
				&& (vars == null || mentions(b.getRight(), vars))) {
			return b.getRight();
		}
		if (isNullaryConstructor(b.getRight()) && !isNullaryConstructor(b.getLeft())
				&& (vars == null || mentions(b.getLeft(), vars))) {
			return b.getLeft();
		}
		return null;
	}

	private boolean resultIsDatatype(final String function) {
		final FunctionDeclaration f = mFunctions.get(function);
		return f != null && f.getTypeParams().length == 0 && isDatatype(f.getOutParam().getType());
	}

	/** {@code t} is a datatype (also through type synonyms); not a map or function type that contains one. */
	private boolean isDatatype(final ASTType t) {
		return resolve(t) instanceof final NamedType nt && mDatatypes.contains(nt.getName());
	}

	private boolean bodyDependsOnParameters(final String function) {
		if (!mBodies.containsKey(function)) {
			return false;
		}
		final Boolean known = mBodyDependsOnParameters.get(function);
		if (known != null) {
			return known;
		}
		final Expression body = simplifiedBody(function);
		mBodyDependsOnParameters.put(function, false);
		final Map<String, ASTType> params = parameters(mFunctions.get(function).getInParams());
		final boolean result = dependentTerm(body, params.keySet(), params) != null;
		mBodyDependsOnParameters.put(function, result);
		return result;
	}

	private static boolean mentions(final Expression e, final Set<String> vars) {
		if (vars.isEmpty()) {
			return false;
		}
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final IdentifierExpression id) {
				if (vars.contains(id.getIdentifier())) {
					found[0] = true;
				}
				return !found[0];
			}
		});
		return found[0];
	}

	// ---------------------------------------------------------------- terms without facts

	/**
	 * A datatype term in the body of the lambda definition {@code ax}, or null: the exporter writes no facts for the
	 * terms of a lambda's body. The lambda's own argument and nullary constructors are not counted: the argument is
	 * replaced by a term of the application, which has its facts there, and the constructors have their axioms.
	 */
	public Expression lambdaBodyTerm(final Axiom ax) {
		if (mDatatypes.isEmpty()) {
			return null;
		}
		final StrataLambdaEncoder.LambdaDefinition def = StrataLambdaEncoder.LambdaDefinition.of(ax);
		final Map<String, ASTType> env = new HashMap<>(parameters(def.parameters().toArray(new VarList[0])));
		return anyDatatypeTerm(def.body(), def.argument(), env);
	}

	/**
	 * Any datatype term in {@code e} other than the variable {@code except} and nullary constructors, or null.
	 * {@code env} gives the types of the free variables of {@code e} that are not global.
	 */
	private Expression anyDatatypeTerm(final Expression e, final String except, final Map<String, ASTType> env) {
		final Expression[] found = { null };
		final Map<String, ASTType> scope = new HashMap<>(env);
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				scope.putAll(parameters(q.getParameters()));
				return found[0] == null;
			}

			@Override
			public boolean visit(final IdentifierExpression id) {
				final String name = id.getIdentifier();
				if (found[0] == null && !name.equals(except) && !isNullaryConstructor(id)) {
					final ASTType t = scope.containsKey(name) ? scope.get(name) : mGlobals.get(name);
					if (t != null && isDatatype(t)) {
						found[0] = id;
					}
				}
				return found[0] == null;
			}

			@Override
			public boolean visit(final FunctionApplication app) {
				if (found[0] == null && (mDatatypeFunctions.contains(app.getIdentifier())
						|| resultIsDatatype(app.getIdentifier()) || bodyHasDatatypeTerm(app.getIdentifier()))) {
					found[0] = app;
				}
				return found[0] == null;
			}

			@Override
			public boolean visit(final ArrayAccessExpression aa) {
				if (found[0] == null) {
					final ASTType t = typeOf(aa, scope);
					if (t == null || isDatatype(t)) {
						found[0] = aa;
					}
				}
				return found[0] == null;
			}

			@Override
			public boolean visit(final BinaryExpression b) {
				if (found[0] == null) {
					found[0] = enumSide(b, null);
				}
				return found[0] == null;
			}
		});
		return found[0];
	}

	private boolean bodyHasDatatypeTerm(final String function) {
		if (!mBodies.containsKey(function)) {
			return false;
		}
		final Boolean known = mBodyHasDatatypeTerm.get(function);
		if (known != null) {
			return known;
		}
		final Expression body = simplifiedBody(function);
		mBodyHasDatatypeTerm.put(function, false);
		final boolean result = anyDatatypeTerm(body, null, parameters(mFunctions.get(function).getInParams())) != null;
		mBodyHasDatatypeTerm.put(function, result);
		return result;
	}

	/** The type of {@code e}, as far as needed for map selects; null if not known. */
	private ASTType typeOf(final Expression e, final Map<String, ASTType> scope) {
		if (e instanceof final IdentifierExpression id) {
			return scope.containsKey(id.getIdentifier()) ? scope.get(id.getIdentifier())
					: mGlobals.get(id.getIdentifier());
		}
		if (e instanceof final FunctionApplication app) {
			final FunctionDeclaration f = mFunctions.get(app.getIdentifier());
			return f == null || f.getTypeParams().length > 0 ? null : f.getOutParam().getType();
		}
		if (e instanceof final ArrayAccessExpression aa) {
			final ASTType t = resolve(typeOf(aa.getArray(), scope));
			return t instanceof final ArrayType at ? at.getValueType() : null;
		}
		if (e instanceof final IfThenElseExpression ite) {
			return typeOf(ite.getThenPart(), scope);
		}
		return null;
	}

	/**
	 * The function types {@code A -> B} whose result type {@code B} has a datatype, each once, at a declaration that
	 * mentions it: the exporter writes no facts for the applications of a function-typed value ({@code $apply}). None
	 * if the program applies no function-typed value: the exporter declares {@code $apply} only if it uses it.
	 *
	 * @param typeString
	 *            prints a type in Strata's terms, for the message
	 */
	public List<Finding> functionTypesWithDatatypeResult(final Unit unit, final Function<ASTType, String> typeString) {
		final List<Finding> result = new ArrayList<>();
		if (mArrow == null || mDatatypes.isEmpty() || Arrays.stream(unit.getDeclarations()).noneMatch(
				d -> StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_APPLY))) {
			return result;
		}
		final Set<String> seen = new HashSet<>();
		for (final Declaration d : unit.getDeclarations()) {
			final Attribute[] attrs = d.getAttributes();
			if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_TYPE)
					|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_OP)
					|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_APPLY)) {
				continue;
			}
			d.accept(new GeneratedBoogieAstVisitor() {
				@Override
				public boolean visit(final NamedType nt) {
					if (returnsDatatype(nt)) {
						final String text = typeString.apply(nt);
						if (seen.add(text)) {
							result.add(new Finding("unsupported: function type `" + text + "`, whose result type "
									+ "has a datatype: the exporter writes no datatype facts for the result of applying "
									+ "a function-typed value or a lambda, so a claim about it could get a false "
									+ "counterexample (a false UNSAFE)", d));
						}
					}
					return true;
				}
			});
		}
		return result;
	}

	/**
	 * {@code t} is a function type whose application gives a datatype value: its result type is a datatype, or a
	 * function type that does so. (A map of datatype values is fine: the exporter writes facts for its selects.)
	 */
	private boolean returnsDatatype(final ASTType type) {
		final ASTType t = resolve(type);
		if (!(t instanceof final NamedType nt) || !nt.getName().equals(mArrow) || nt.getTypeArgs() == null
				|| nt.getTypeArgs().length != 2) {
			return false;
		}
		return isDatatype(nt.getTypeArgs()[1]) || returnsDatatype(nt.getTypeArgs()[1]);
	}

	// ---------------------------------------------------------------- messages

	/** {@code e} in Strata's terms, for messages: Strata names, bound variables without their suffix. */
	public String text(final Expression e) {
		if (e instanceof final IdentifierExpression id) {
			final String name = id.getIdentifier();
			if (mMap.getGlobals().containsKey(name)) {
				return mMap.getGlobals().get(name).name();
			}
			return StrataNames.decode(BOUND_SUFFIX.matcher(name).replaceFirst("").replaceFirst("^\\$x\\$", ""));
		}
		if (e instanceof final FunctionApplication app) {
			final StringBuilder sb = new StringBuilder(strataName(app.getIdentifier())).append('(');
			for (int i = 0; i < app.getArguments().length; i++) {
				sb.append(i == 0 ? "" : ", ").append(text(app.getArguments()[i]));
			}
			return sb.append(')').toString();
		}
		if (e instanceof final ArrayAccessExpression aa) {
			final StringBuilder sb = new StringBuilder(text(aa.getArray())).append('[');
			for (int i = 0; i < aa.getIndices().length; i++) {
				sb.append(i == 0 ? "" : ", ").append(text(aa.getIndices()[i]));
			}
			return sb.append(']').toString();
		}
		if (e instanceof final IntegerLiteral lit) {
			return lit.getValue();
		}
		if (e instanceof final BooleanLiteral lit) {
			return Boolean.toString(lit.getValue());
		}
		return BoogiePrettyPrinter.print(e);
	}

	// ---------------------------------------------------------------- helpers

	private static Expression bool(final Expression old, final boolean value) {
		return annotated(old, new BooleanLiteral(old.getLocation(), value));
	}

	private static <T extends Expression> T annotated(final Expression old, final T replacement) {
		ModelUtils.copyAnnotations(old, replacement);
		return replacement;
	}
}
