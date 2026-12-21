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
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieAstCopier;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieSubstitution;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BooleanLiteral;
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
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Trigger;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogiePrettyPrinter;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;

/**
 * Replaces quantifiers over simple datatypes by their cases, one per constructor, where the result means in Ultimate
 * what the quantifier means in Strata (docs/strata-frontend/pruning.md, part 2).
 *
 * Every value of a datatype is built by exactly one constructor, so in Strata
 *
 * <pre>
 * forall x : D, rest :: B   is   AND_i  forall rest, y_i :: B[x := C_i(y_i)]
 * exists x : D, rest :: B   is   OR_i   exists rest, y_i :: B[x := C_i(y_i)]
 * </pre>
 *
 * with fresh variables {@code y_i} for the fields of the constructor {@code C_i}, and no quantifier where nothing is
 * left to bind. In Ultimate the datatype is an uninterpreted type, and its testers, selectors and constructors are
 * uninterpreted functions with facts the exporter writes only for the terms the program mentions; for a term that
 * mentions a bound variable, these facts only guard the body. A bound variable is therefore expanded only if the result
 * has no datatype term that depends on a fresh variable, and the result needs no facts:
 * <ul>
 * <li>before: the body uses {@code x} only through selectors and constructors (no other datatype term in it depends on
 * {@code x} or on a bound variable whose type has no datatype);</li>
 * <li>after the substitution, testers, selectors and tags of the new constructor terms, and of nullary constructors,
 * are evaluated, equalities between constructor terms decided, {@code C(y) == t} written
 * {@code isC(t) && sel_1(t) == y_1 && ...} (fields of built-in, uninterpreted or enum types only), and literal truth
 * values propagated;</li>
 * <li>after: no tester, selector, tag or constructor is applied to a term with a fresh variable, and each fresh
 * variable of a datatype type has been expanded in turn.</li>
 * </ul>
 * Otherwise the quantifier is left as it is, and {@link StrataSupportChecker}'s witness rule judges it. A nullary
 * constructor is a constant whose facts are axioms, so a datatype whose constructors are all nullary (an enumeration)
 * always expands.
 *
 * A datatype is simple ("expandable") if it has no type parameters, at least one constructor, no size function (which
 * the exporter writes for recursive blocks only), and each field has a built-in primitive type, a map type over such
 * types, an uninterpreted type, or a simple datatype. The expansion is repeated for the fields, and ends because they
 * are smaller.
 *
 * Triggers of an expanded quantifier are dropped, since they mention the bound variable; dropping a trigger keeps the
 * meaning. The definition of a lifted lambda keeps its own quantifier, which {@link StrataLambdaEncoder} reads, and
 * termination lemmas, whose form the checker reads, are left as they are.
 */
public final class StrataDatatypeQuantifiers {

	public static final String ATTR_TESTER = "strata_tester";
	public static final String ATTR_SELECTOR = "strata_selector";
	/** The suffixes of the exporter's functions of a datatype {@code D}: {@code D$tag} and {@code D$size}. */
	public static final List<String> DATATYPE_FUNCTION_SUFFIXES = List.of("$tag", "$size");
	private static final String TAG_SUFFIX = "$tag";
	private static final String SIZE_SUFFIX = "$size";

	/** A constructor: its Boogie name, index (the value of {@code D$tag}), fields, tester and selectors. */
	private record Constructor(String name, int index, List<String> fields, List<ASTType> fieldTypes, String tester,
			List<String> selectors) {
		boolean isNullary() {
			return fields.isEmpty();
		}
	}

	/** A simple datatype: its constructors in the exporter's order, and its tag function (null for one constructor). */
	private record Datatype(String name, List<Constructor> constructors, String tag) {
	}

	/** What a function of a datatype computes on a constructor term. */
	private record Accessor(Datatype datatype, int constructor, int field) {
		static final int TESTER = -1;
		static final int TAG = -2;
	}

	/**
	 * The unit with the quantifiers expanded, and the number of bound variables expanded.
	 */
	public record Result(Unit unit, int expandedVariables) {
	}

	private final StrataSourceMap mMap;
	private final Map<String, TypeDeclaration> mTypes = new HashMap<>();
	private final Map<String, List<Declaration>> mConstructorDecls = new HashMap<>();
	private final Map<String, List<FunctionDeclaration>> mTesters = new HashMap<>();
	private final Map<String, List<FunctionDeclaration>> mSelectors = new HashMap<>();
	private final Set<String> mFunctions = new HashSet<>();
	/** The testers, selectors, tags, sizes and constructors of all datatypes, and their nullary constructors. */
	private final Set<String> mDatatypeFunctions = new HashSet<>();
	private final Set<String> mNullaryNames = new HashSet<>();
	/** Uninterpreted types without parameters: no datatype, synonym, or Strata type (strings, function types). */
	private final Set<String> mUninterpreted = new HashSet<>();
	/** Simple datatypes; null for a datatype that is not simple. Filled on demand. */
	private final Map<String, Datatype> mDatatypes = new HashMap<>();
	private final Set<String> mVisiting = new HashSet<>();
	/** Functions of simple datatypes, and nullary constructors, by name. */
	private final Map<String, Accessor> mAccessors = new HashMap<>();
	private final Map<String, Accessor> mNullaryConstructors = new HashMap<>();
	private final Map<String, Accessor> mConstructors = new HashMap<>();
	/** Every name in the unit, and the fresh variables made so far. */
	private final Set<String> mNames = new HashSet<>();
	private final Set<String> mFresh = new HashSet<>();
	private int mExpanded;

	private StrataDatatypeQuantifiers(final StrataSourceMap map) {
		mMap = map;
	}

	/**
	 * @return {@code unit} with every quantifier over a simple datatype expanded; the same object if there is none
	 * @throws StrataExporterException
	 *             if the declarations of a datatype do not have the exporter's form
	 */
	public static Result expand(final Unit unit, final StrataSourceMap map) {
		return new StrataDatatypeQuantifiers(map).run(unit);
	}

	private Result run(final Unit unit) {
		collect(unit);
		if (mTypes.isEmpty()) {
			return new Result(unit, 0);
		}
		final Expander expander = new Expander();
		final Declaration[] decls = unit.getDeclarations();
		final Declaration[] result = new Declaration[decls.length];
		boolean changed = false;
		for (int i = 0; i < decls.length; i++) {
			result[i] = expander.declaration(decls[i]);
			changed |= result[i] != decls[i];
		}
		if (!changed) {
			return new Result(unit, 0);
		}
		final Unit expanded = new Unit(unit.getLocation(), result);
		ModelUtils.copyAnnotations(unit, expanded);
		return new Result(expanded, mExpanded);
	}

	// ---------------------------------------------------------------- the datatypes

	private void collect(final Unit unit) {
		for (final Declaration d : unit.getDeclarations()) {
			final Attribute[] attrs = d.getAttributes();
			if (d instanceof final TypeDeclaration td) {
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_DATATYPE)) {
					mTypes.put(td.getIdentifier(), td);
				} else if (!StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_TYPE)
						&& td.getTypeParams().length == 0 && td.getSynonym() == null) {
					mUninterpreted.add(td.getIdentifier());
				}
			} else if (d instanceof final ConstDeclaration cd
					&& StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_CONSTRUCTOR)
					&& cd.getVarList().getType() instanceof final NamedType nt) {
				mConstructorDecls.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(cd);
				mNullaryNames.addAll(Arrays.asList(cd.getVarList().getIdentifiers()));
			} else if (d instanceof final FunctionDeclaration f) {
				mFunctions.add(f.getIdentifier());
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_CONSTRUCTOR)
						|| StrataSupportChecker.hasAttribute(attrs, ATTR_TESTER)
						|| StrataSupportChecker.hasAttribute(attrs, ATTR_SELECTOR)
						|| StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_RANK)) {
					mDatatypeFunctions.add(f.getIdentifier());
				}
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_CONSTRUCTOR)
						&& f.getOutParam().getType() instanceof final NamedType nt) {
					mConstructorDecls.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(f);
				} else if (f.getInParams().length == 1 && f.getInParams()[0].getType() instanceof final NamedType nt) {
					if (StrataSupportChecker.hasAttribute(attrs, ATTR_TESTER)) {
						mTesters.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(f);
					} else if (StrataSupportChecker.hasAttribute(attrs, ATTR_SELECTOR)) {
						mSelectors.computeIfAbsent(nt.getName(), k -> new ArrayList<>()).add(f);
					}
				}
			}
		}
		for (final String dt : mTypes.keySet()) {
			for (final String suffix : DATATYPE_FUNCTION_SUFFIXES) {
				if (mFunctions.contains(dt + suffix)) {
					mDatatypeFunctions.add(dt + suffix);
				}
			}
		}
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
	}

	/** The simple datatype named {@code name}, or null if it is not one. */
	private Datatype datatype(final String name) {
		if (mDatatypes.containsKey(name)) {
			return mDatatypes.get(name);
		}
		if (!mVisiting.add(name)) {
			// recursive
			return null;
		}
		final Datatype dt = simpleDatatype(name);
		mVisiting.remove(name);
		mDatatypes.put(name, dt);
		if (dt != null) {
			register(dt);
		}
		return dt;
	}

	private Datatype simpleDatatype(final String name) {
		final TypeDeclaration td = mTypes.get(name);
		final List<Declaration> ctorDecls = mConstructorDecls.getOrDefault(name, List.of());
		if (td == null || td.getTypeParams().length > 0 || ctorDecls.isEmpty()
				|| mFunctions.contains(name + SIZE_SUFFIX)) {
			return null;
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
				if (f.getTypeParams().length > 0) {
					return null;
				}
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
		for (final List<ASTType> ts : fieldTypes) {
			for (final ASTType t : ts) {
				if (!isSimpleFieldType(t)) {
					return null;
				}
			}
		}
		// The tester and selectors of each constructor, by their Strata names: `D..isC` and `D..f`.
		final Map<String, String> testers = strataNames(mTesters.getOrDefault(name, List.of()));
		final Map<String, String> selectors = strataNames(mSelectors.getOrDefault(name, List.of()));
		final String prefix = datatypePrefix(name, names.get(0), testers);
		final List<Constructor> constructors = new ArrayList<>();
		for (int i = 0; i < names.size(); i++) {
			final String tester = testers.get(prefix + "..is" + strataName(names.get(i)));
			if (tester == null) {
				throw malformed(name, "no tester for the constructor " + names.get(i));
			}
			final List<String> sels = new ArrayList<>();
			for (final String field : fields.get(i)) {
				final String sel = selectors.get(prefix + ".." + StrataNames.decode(field));
				if (sel == null) {
					throw malformed(name, "no selector for the field " + field + " of the constructor " + names.get(i));
				}
				sels.add(sel);
			}
			constructors.add(new Constructor(names.get(i), i, fields.get(i), fieldTypes.get(i), tester, sels));
		}
		if (testers.size() != names.size()) {
			throw malformed(name, testers.size() + " testers for " + names.size() + " constructors");
		}
		final String tag = name + TAG_SUFFIX;
		if (names.size() > 1 && !mFunctions.contains(tag)) {
			throw malformed(name, "no function " + tag + " for its " + names.size() + " constructors");
		}
		return new Datatype(name, constructors, names.size() > 1 ? tag : null);
	}

	/** The Strata name of each function (from the source map), mapped to its Boogie name. */
	private Map<String, String> strataNames(final List<FunctionDeclaration> functions) {
		final Map<String, String> result = new HashMap<>();
		for (final FunctionDeclaration f : functions) {
			result.put(strataName(f.getIdentifier()), f.getIdentifier());
		}
		return result;
	}

	private String strataName(final String boogieName) {
		final NameInfo info = mMap.getGlobals().get(boogieName);
		if (info == null) {
			throw new StrataExporterException("The source map of the Strata to Boogie exporter has no Strata name for "
					+ "the datatype function " + boogieName);
		}
		return info.name();
	}

	/** {@code D} in the Strata names {@code D..isC} of the testers of the datatype {@code name}. */
	private String datatypePrefix(final String name, final String firstConstructor, final Map<String, String> testers) {
		final String suffix = "..is" + strataName(firstConstructor);
		for (final String tester : testers.keySet()) {
			if (tester.endsWith(suffix)) {
				return tester.substring(0, tester.length() - suffix.length());
			}
		}
		throw malformed(name, "no tester for the constructor " + firstConstructor);
	}

	private boolean isSimpleFieldType(final ASTType t) {
		if (t instanceof PrimitiveType) {
			return true;
		}
		if (t instanceof final ArrayType at) {
			return isSimpleMapComponent(at.getValueType())
					&& Arrays.stream(at.getIndexTypes()).allMatch(this::isSimpleMapComponent);
		}
		if (t instanceof final NamedType nt) {
			if (mTypes.containsKey(nt.getName())) {
				return (nt.getTypeArgs() == null || nt.getTypeArgs().length == 0) && datatype(nt.getName()) != null;
			}
			return isUninterpreted(nt);
		}
		return false;
	}

	/** A component of a map type in a field: no datatype, so that no bound variable needs the exporter's facts. */
	private boolean isSimpleMapComponent(final ASTType t) {
		if (t instanceof PrimitiveType) {
			return true;
		}
		if (t instanceof final ArrayType at) {
			return isSimpleMapComponent(at.getValueType())
					&& Arrays.stream(at.getIndexTypes()).allMatch(this::isSimpleMapComponent);
		}
		return t instanceof final NamedType nt && !mTypes.containsKey(nt.getName()) && isUninterpreted(nt);
	}

	/** {@code nt} names an uninterpreted type without parameters: no synonym, no Strata type, no function type. */
	private boolean isUninterpreted(final NamedType nt) {
		return (nt.getTypeArgs() == null || nt.getTypeArgs().length == 0) && mUninterpreted.contains(nt.getName());
	}

	private void register(final Datatype dt) {
		for (final Constructor c : dt.constructors()) {
			final Accessor ctor = new Accessor(dt, c.index(), Accessor.TESTER);
			if (c.isNullary()) {
				mNullaryConstructors.put(c.name(), ctor);
			} else {
				mConstructors.put(c.name(), ctor);
			}
			mAccessors.put(c.tester(), ctor);
			for (int j = 0; j < c.selectors().size(); j++) {
				mAccessors.put(c.selectors().get(j), new Accessor(dt, c.index(), j));
			}
		}
		if (dt.tag() != null) {
			mAccessors.put(dt.tag(), new Accessor(dt, -1, Accessor.TAG));
		}
	}

	private static StrataExporterException malformed(final String datatype, final String why) {
		return new StrataExporterException("The datatype " + datatype + " written by the Strata to Boogie exporter "
				+ "does not have the expected form: " + why);
	}

	// ---------------------------------------------------------------- the expansion

	private final class Expander extends BoogieTransformer {

		Declaration declaration(final Declaration d) {
			if (d instanceof final Axiom ax && ax.getFormula() instanceof final QuantifierExpression q
					&& StrataSupportChecker.hasAttribute(ax.getAttributes(), StrataSupportChecker.ATTR_LAMBDA_DEF)) {
				// The definition of a lambda: its own quantifier stays, its body is expanded.
				final Expression sub = processExpression(q.getSubformula());
				if (sub == q.getSubformula()) {
					return d;
				}
				final QuantifierExpression nq = annotated(q, new QuantifierExpression(q.getLocation(), q.isUniversal(),
						q.getTypeParams(), q.getParameters(), q.getAttributes(), sub));
				final Axiom result = new Axiom(ax.getLocation(), ax.getAttributes(), nq);
				ModelUtils.copyAnnotations(ax, result);
				return result;
			}
			if (d instanceof Axiom && StrataSupportChecker.hasAttribute(d.getAttributes(),
					StrataSupportChecker.ATTR_REC_DEF)
					|| d instanceof Procedure && StrataSupportChecker.hasAttribute(d.getAttributes(),
							StrataSupportChecker.ATTR_TERMINATION)) {
				// Dropped by the checker, or read by it in the exporter's form.
				return d;
			}
			final Declaration result = processDeclaration(d);
			if (result != d) {
				ModelUtils.copyAnnotations(d, result);
			}
			return result;
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			final Expression e = super.processExpression(expr);
			if (e instanceof final QuantifierExpression q) {
				return expandAll(q);
			}
			return e;
		}
	}

	/** {@code q} with the bound variables of simple datatypes expanded where that is exact, recursively. */
	private Expression expandAll(final QuantifierExpression q) {
		if (q.getTypeParams().length > 0) {
			return q;
		}
		for (final VarList vl : q.getParameters()) {
			if (!(vl.getType() instanceof final NamedType nt)
					|| nt.getTypeArgs() != null && nt.getTypeArgs().length > 0 || !mTypes.containsKey(nt.getName())) {
				continue;
			}
			final Datatype dt = datatype(nt.getName());
			if (dt == null) {
				continue;
			}
			for (final String x : vl.getIdentifiers()) {
				if (onlyThroughAccessors(q, x)) {
					final Expression expanded = expand(q, x, dt);
					if (expanded != null) {
						return expanded;
					}
				}
			}
		}
		return q;
	}

	/**
	 * The cases of {@code q} for the bound variable {@code x} of the simple datatype {@code dt}, or null if a datatype
	 * term with a fresh variable is left, which would need the facts of all values of a datatype.
	 */
	private Expression expand(final QuantifierExpression q, final String x, final Datatype dt) {
		final ILocation loc = q.getLocation();
		final boolean all = q.isUniversal();
		final List<VarList> rest = new ArrayList<>();
		for (final VarList vl : q.getParameters()) {
			final String[] ids = Arrays.stream(vl.getIdentifiers()).filter(id -> !id.equals(x)).toArray(String[]::new);
			if (ids.length == vl.getIdentifiers().length) {
				rest.add(vl);
			} else if (ids.length > 0) {
				rest.add(new VarList(vl.getLocation(), ids, vl.getType()));
			}
		}
		final Attribute[] attrs = q.getAttributes() == null ? new Attribute[0]
				: Arrays.stream(q.getAttributes()).filter(a -> !(a instanceof Trigger)).toArray(Attribute[]::new);
		final Set<String> fresh = new HashSet<>();
		// Fresh variables of datatype types must be expanded in turn: the exporter's facts for them are gone.
		final Set<String> freshDatatype = new HashSet<>();
		Expression result = null;
		for (final Constructor c : dt.constructors()) {
			final List<VarList> params = new ArrayList<>(rest);
			final Expression value;
			if (c.isNullary()) {
				value = new IdentifierExpression(loc, c.name());
			} else {
				final Expression[] args = new Expression[c.fields().size()];
				for (int j = 0; j < args.length; j++) {
					final String y = fresh(x, c.fields().get(j));
					(mentionsDatatype(c.fieldTypes().get(j)) ? freshDatatype : fresh).add(y);
					args[j] = new IdentifierExpression(loc, y);
					params.add(new VarList(loc, new String[] { y }, copy(c.fieldTypes().get(j))));
				}
				value = new FunctionApplication(loc, c.name(), args);
			}
			Expression body = new BoogieSubstitution(Map.of(x, value)) {
				Expression apply(final Expression e) {
					return processExpression(e);
				}
			}.apply(q.getSubformula());
			body = new Simplifier().apply(body);
			Expression caseFormula = body;
			if (!params.isEmpty() && !(body instanceof BooleanLiteral)) {
				final QuantifierExpression nq = new QuantifierExpression(loc, all, new String[0],
						params.toArray(new VarList[params.size()]), attrs, body);
				caseFormula = expandAll(nq);
			}
			result = result == null ? caseFormula : all ? and(loc, result, caseFormula) : or(loc, result, caseFormula);
		}
		if (dependsOn(result, fresh, false) || dependsOn(result, freshDatatype, true)) {
			return null;
		}
		mExpanded++;
		return copy(result);
	}

	/**
	 * Whether the body of {@code q} uses {@code x} only through selectors and constructors of simple datatypes: no other
	 * datatype term in it depends on {@code x}, nor on a bound variable of {@code q} whose type has no datatype. Each
	 * datatype term has facts in the exporter's output, so such a term shows as an argument of a tester, selector, tag,
	 * size or constructor, or in an equality with a nullary constructor.
	 */
	private boolean onlyThroughAccessors(final QuantifierExpression q, final String x) {
		final Set<String> plain = new HashSet<>();
		for (final VarList vl : q.getParameters()) {
			if (!mentionsDatatype(vl.getType())) {
				plain.addAll(Arrays.asList(vl.getIdentifiers()));
			}
		}
		final Set<String> bound = new HashSet<>(plain);
		bound.add(x);
		final boolean[] ok = { true };
		q.getSubformula().accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				if (mDatatypeFunctions.contains(app.getIdentifier())) {
					for (final Expression a : app.getArguments()) {
						if (dependsOn(a, bound, true) && !isAccessorTerm(a, x, plain)) {
							ok[0] = false;
						}
					}
				}
				return ok[0];
			}

			@Override
			public boolean visit(final BinaryExpression b) {
				if (b.getOperator() == BinaryExpression.Operator.COMPEQ
						|| b.getOperator() == BinaryExpression.Operator.COMPNEQ) {
					for (final Expression[] sides : new Expression[][] { { b.getLeft(), b.getRight() },
							{ b.getRight(), b.getLeft() } }) {
						if (sides[0] instanceof final IdentifierExpression id
								&& mNullaryNames.contains(id.getIdentifier()) && dependsOn(sides[1], bound, true)
								&& !isAccessorTerm(sides[1], x, plain)) {
							ok[0] = false;
						}
					}
				}
				return ok[0];
			}
		});
		return ok[0];
	}

	/**
	 * {@code e} is {@code x}, or a selector or constructor of a simple datatype applied to such terms and to terms that
	 * mention neither {@code x} nor a variable in {@code plain}.
	 */
	private boolean isAccessorTerm(final Expression e, final String x, final Set<String> plain) {
		if (e instanceof final IdentifierExpression id) {
			return id.getIdentifier().equals(x) || !plain.contains(id.getIdentifier());
		}
		if (e instanceof final FunctionApplication app) {
			final Accessor acc = mAccessors.get(app.getIdentifier());
			final boolean selector = acc != null && acc.field() >= 0;
			if (selector || mConstructors.containsKey(app.getIdentifier())) {
				return Arrays.stream(app.getArguments()).allMatch(a -> isAccessorTerm(a, x, plain));
			}
		}
		final Set<String> both = new HashSet<>(plain);
		both.add(x);
		return !dependsOn(e, both, true);
	}

	/**
	 * Whether {@code e} mentions a variable in {@code vars} ({@code anywhere}), or applies a tester, selector, tag,
	 * size or constructor to a term that mentions one (not {@code anywhere}).
	 */
	private boolean dependsOn(final Expression e, final Set<String> vars, final boolean anywhere) {
		if (vars.isEmpty()) {
			return false;
		}
		final boolean[] found = { false };
		e.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final IdentifierExpression id) {
				if (anywhere && vars.contains(id.getIdentifier())) {
					found[0] = true;
				}
				return !found[0];
			}

			@Override
			public boolean visit(final FunctionApplication app) {
				if (!anywhere && mDatatypeFunctions.contains(app.getIdentifier())
						&& Arrays.stream(app.getArguments()).anyMatch(a -> dependsOn(a, vars, true))) {
					found[0] = true;
				}
				return !found[0];
			}
		});
		return found[0];
	}

	/** {@code t} is a simple datatype whose constructors are all nullary. */
	private boolean isEnum(final ASTType t) {
		if (!(t instanceof final NamedType nt) || !mTypes.containsKey(nt.getName())) {
			return false;
		}
		final Datatype dt = datatype(nt.getName());
		return dt != null && dt.constructors().stream().allMatch(Constructor::isNullary);
	}

	private boolean mentionsDatatype(final ASTType t) {
		if (t instanceof final NamedType nt) {
			return mTypes.containsKey(nt.getName()) || nt.getTypeArgs() != null
					&& Arrays.stream(nt.getTypeArgs()).anyMatch(this::mentionsDatatype);
		}
		if (t instanceof final ArrayType at) {
			return mentionsDatatype(at.getValueType())
					|| Arrays.stream(at.getIndexTypes()).anyMatch(this::mentionsDatatype);
		}
		return false;
	}

	private String fresh(final String x, final String field) {
		String name = x + "$" + field;
		int n = 0;
		while (mNames.contains(name)) {
			name = x + "$" + field + "$" + n++;
		}
		mNames.add(name);
		mFresh.add(name);
		return name;
	}

	// ---------------------------------------------------------------- simplification

	/**
	 * Evaluates testers, selectors and tags of the new constructor terms and of nullary constructors, decides
	 * equalities between them, and propagates literal truth values. A new constructor term is an application of a
	 * constructor to fresh variables; the guard of its quantifier states its tag, testers and selectors.
	 */
	private final class Simplifier extends BoogieTransformer {

		Expression apply(final Expression e) {
			return processExpression(e);
		}

		@Override
		protected Expression processExpression(final Expression expr) {
			final Expression e = super.processExpression(expr);
			if (e instanceof final FunctionApplication app && app.getArguments().length == 1
					&& mAccessors.containsKey(app.getIdentifier())) {
				final Accessor acc = mAccessors.get(app.getIdentifier());
				final Constructed term = constructed(app.getArguments()[0]);
				if (term != null && term.datatype() == acc.datatype()) {
					if (acc.field() == Accessor.TAG) {
						return annotated(e, new IntegerLiteral(e.getLocation(), Integer.toString(term.constructor())));
					}
					if (acc.field() == Accessor.TESTER) {
						return bool(e, term.constructor() == acc.constructor());
					}
					if (term.constructor() == acc.constructor()) {
						return term.args()[acc.field()];
					}
				}
				return e;
			}
			if (e instanceof final BinaryExpression b) {
				return simplifyBinary(b);
			}
			if (e instanceof final UnaryExpression u && u.getOperator() == UnaryExpression.Operator.LOGICNEG
					&& u.getExpr() instanceof final BooleanLiteral l) {
				return bool(e, !l.getValue());
			}
			if (e instanceof final IfThenElseExpression ite && ite.getCondition() instanceof final BooleanLiteral l) {
				return l.getValue() ? ite.getThenPart() : ite.getElsePart();
			}
			if (e instanceof final QuantifierExpression q && q.getSubformula() instanceof final BooleanLiteral l) {
				// Boogie's types are not empty.
				return bool(e, l.getValue());
			}
			return e;
		}

		private Expression simplifyBinary(final Expression e) {
			if (!(e instanceof final BinaryExpression b)) {
				return e;
			}
			final Expression l = b.getLeft();
			final Expression r = b.getRight();
			switch (b.getOperator()) {
			case COMPEQ:
			case COMPNEQ: {
				final Expression eq = decideEquality(b, l, r);
				if (eq == null) {
					return b;
				}
				return b.getOperator() == BinaryExpression.Operator.COMPEQ ? eq : not(b, eq);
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

		/** {@code l == r} decided or reduced to the fields, or null. */
		private Expression decideEquality(final Expression b, final Expression l, final Expression r) {
			if (BoogiePrettyPrinter.print(l).equals(BoogiePrettyPrinter.print(r))) {
				return bool(b, true);
			}
			final Constructed cl = constructed(l);
			final Constructed cr = constructed(r);
			if (cl != null && cr == null && cl.args().length > 0) {
				return fieldsOf(b, cl, r);
			}
			if (cr != null && cl == null && cr.args().length > 0) {
				return fieldsOf(b, cr, l);
			}
			if (cl == null || cr == null || cl.datatype() != cr.datatype()) {
				return null;
			}
			if (cl.constructor() != cr.constructor()) {
				return bool(b, false);
			}
			Expression result = bool(b, true);
			for (int j = 0; j < cl.args().length; j++) {
				final Expression eq = new BinaryExpression(b.getLocation(), BinaryExpression.Operator.COMPEQ,
						cl.args()[j], cr.args()[j]);
				result = simplifyBinary(new BinaryExpression(b.getLocation(), BinaryExpression.Operator.LOGICAND,
						result, simplifyBinary(eq)));
			}
			return result;
		}

		/**
		 * {@code C(y) == t} as {@code isC(t) && sel_1(t) == y_1 && ...}, or null. Only if no field of {@code C} has a
		 * datatype type other than an enum: the exporter writes facts for the fields of {@code t} of finite types only.
		 */
		private Expression fieldsOf(final Expression b, final Constructed c, final Expression t) {
			final Constructor ctor = c.datatype().constructors().get(c.constructor());
			for (final ASTType ft : ctor.fieldTypes()) {
				if (mentionsDatatype(ft) && !isEnum(ft)) {
					return null;
				}
			}
			final ILocation loc = b.getLocation();
			Expression result = new FunctionApplication(loc, ctor.tester(), new Expression[] { t });
			for (int j = 0; j < c.args().length; j++) {
				result = new BinaryExpression(loc, BinaryExpression.Operator.LOGICAND, result,
						new BinaryExpression(loc, BinaryExpression.Operator.COMPEQ,
								new FunctionApplication(loc, ctor.selectors().get(j), new Expression[] { t }),
								c.args()[j]));
			}
			return result;
		}

		private Expression not(final Expression old, final Expression e) {
			if (e instanceof final BooleanLiteral l) {
				return bool(old, !l.getValue());
			}
			return annotated(old, new UnaryExpression(old.getLocation(), UnaryExpression.Operator.LOGICNEG, e));
		}
	}

	/** A nullary constructor, or a constructor applied to fresh variables only. */
	private record Constructed(Datatype datatype, int constructor, Expression[] args) {
	}

	private Constructed constructed(final Expression e) {
		if (e instanceof final IdentifierExpression id && mNullaryConstructors.containsKey(id.getIdentifier())) {
			final Accessor acc = mNullaryConstructors.get(id.getIdentifier());
			return new Constructed(acc.datatype(), acc.constructor(), new Expression[0]);
		}
		if (e instanceof final FunctionApplication app && mConstructors.containsKey(app.getIdentifier())
				&& Arrays.stream(app.getArguments())
						.allMatch(a -> a instanceof final IdentifierExpression id && mFresh.contains(id.getIdentifier()))) {
			final Accessor acc = mConstructors.get(app.getIdentifier());
			return new Constructed(acc.datatype(), acc.constructor(), app.getArguments());
		}
		return null;
	}

	// ---------------------------------------------------------------- helpers

	private static Expression and(final ILocation loc, final Expression a, final Expression b) {
		if (a instanceof final BooleanLiteral l) {
			return l.getValue() ? b : a;
		}
		if (b instanceof final BooleanLiteral l) {
			return l.getValue() ? a : b;
		}
		return new BinaryExpression(loc, BinaryExpression.Operator.LOGICAND, a, b);
	}

	private static Expression or(final ILocation loc, final Expression a, final Expression b) {
		if (a instanceof final BooleanLiteral l) {
			return l.getValue() ? a : b;
		}
		if (b instanceof final BooleanLiteral l) {
			return l.getValue() ? b : a;
		}
		return new BinaryExpression(loc, BinaryExpression.Operator.LOGICOR, a, b);
	}


	private static Expression bool(final Expression old, final boolean value) {
		return annotated(old, new BooleanLiteral(old.getLocation(), value));
	}

	private static <T extends Expression> T annotated(final Expression old, final T replacement) {
		ModelUtils.copyAnnotations(old, replacement);
		return replacement;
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
