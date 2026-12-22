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
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import java.util.regex.Pattern;

import de.uni_freiburg.informatik.ultimate.boogie.ast.ASTType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayType;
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
import de.uni_freiburg.informatik.ultimate.boogie.ast.IntegerLiteral;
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
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;

/**
 * Over-approximates three constructs that Ultimate cannot translate exactly, instead of rejecting them, and flags every
 * place where the over-approximation could matter, so that a counterexample that could depend on it is reported as
 * unknown, never as a violation (docs/strata-frontend/OVERAPPROX.md):
 * <ul>
 * <li><b>strings</b>: the type stays the exporter's uninterpreted type, each string operation an uninterpreted function.
 * String literals stay constants; distinct literals are made distinct through an injective code function, which holds
 * for Strata's strings;</li>
 * <li><b>{@code rec} functions applied to non-ground arguments</b>: the function stays uninterpreted (with the values of
 * the ground applications that the exporter computed);</li>
 * <li><b>datatype quantifiers in axioms</b> that the witness rule rejects: the axiom is dropped or kept
 * ({@link DatatypeAxioms}).</li>
 * </ul>
 * Each change keeps every execution of the Strata program (an uninterpreted function admits the real one, the facts
 * added are true, a dropped axiom removes an assumption), so a proof stays sound.
 *
 * <b>The flag.</b> Ultimate reports a counterexample as unknown if it passes a statement that applies a function with
 * the attribute {@code {:overapproximation "reason"}}. The over-approximated functions do not get the attribute
 * themselves: Ultimate would replace each application by a fresh variable, which is no function, cannot depend on
 * bound variables, and is not allowed in axioms. Instead, each reason gets a marker {@code $oa$K()}, a nullary
 * function with the attribute, and a statement {@code assume $oa$K();}, which means {@code assume true}, is inserted:
 * <ul>
 * <li>right before each statement that uses an over-approximated function (directly or through the bodies of the
 * functions it applies, which Ultimate inlines); before a loop if its condition or an invariant uses one;</li>
 * <li>at the start of the body of a procedure whose contract uses one, and before each call of it;</li>
 * <li>at the start of every procedure body, if the over-approximation can matter without a statement: an axiom that
 * uses an over-approximated function, a dropped or kept datatype axiom, or a quantifier over a type that mentions
 * strings (the uninterpreted sort may have finitely many elements, Strata's strings do not). Every trace starts at
 * the start of a procedure body.</li>
 * </ul>
 * The markers are statements the backtranslation hides ({@link #getMarkers()}).
 *
 * {@link StrataSupportChecker} asks this class which constructs it may accept instead of rejecting, and records the
 * datatype axioms. {@link #dropAxioms} runs on the checked unit, {@link #mark} on the unit that
 * {@link StrataLambdaEncoder} returns, so that the flags are computed on what Ultimate gets.
 */
public final class StrataOverapproximator {

	/** What to do with an axiom whose datatype quantifier the witness rule rejects. */
	public enum DatatypeAxioms {
		/** Remove the axiom: fewer assumptions, and no quantifier over a datatype for the solver. */
		DROP,
		/** Keep the axiom: it holds in every model of the Strata program. */
		KEEP
	}

	/** The Strata name of the string type. */
	public static final String STRING_TYPE = "string";

	private static final Pattern STRING_OPERATION = Pattern.compile("(Str|CpStr|U8Str|U16Str|U32Str)\\..*");
	private static final String ATTR_OVERAPPROXIMATION = "overapproximation";
	private static final String PREFIX = "$oa$";

	/** A reason for a flag: the text Ultimate prints after "overapproximation of", and the Boogie location. */
	private record Reason(String text, ILocation location) {
	}

	private final boolean mEnabled;
	private final DatatypeAxioms mDatatypeAxioms;
	private final ILogger mLogger;

	/** The axioms whose datatype quantifiers the checker would reject, with its messages. */
	private final Map<Axiom, List<String>> mDatatypeAxiomMessages = new IdentityHashMap<>();
	private final List<Reason> mAxiomReasons = new ArrayList<>();
	private final List<Statement> mMarkers = new ArrayList<>();

	// State of one run of mark().
	private final Map<String, String> mMarkerFunctions = new LinkedHashMap<>();
	private final Set<String> mStringTypes = new HashSet<>();
	private final Map<String, String> mStringOperations = new HashMap<>();
	private final Set<String> mRecFunctions = new HashSet<>();
	private final Set<String> mConstants = new HashSet<>();
	private final Map<String, Set<String>> mFunctionReasons = new HashMap<>();
	private StrataSourceMap mMap;
	/** The string types of the unit {@link #accepts} was last asked about. */
	private Unit mStringTypesOf;
	private Set<String> mStringTypesCache;

	public StrataOverapproximator(final boolean enabled, final DatatypeAxioms datatypeAxioms, final ILogger logger) {
		mEnabled = enabled;
		mDatatypeAxioms = datatypeAxioms;
		mLogger = logger;
	}

	/** An instance that accepts nothing: the checker then rejects as before. */
	public static StrataOverapproximator disabled() {
		return new StrataOverapproximator(false, DatatypeAxioms.DROP, null);
	}

	public boolean isEnabled() {
		return mEnabled;
	}

	// ---------------------------------------------------------------- questions of the checker

	/**
	 * Whether the opaque declaration {@code d} of {@code unit} is over-approximated: the string type, a string
	 * operation over strings, integers, reals and Booleans, or a string literal.
	 */
	public boolean accepts(final Unit unit, final Declaration d) {
		if (!mEnabled) {
			return false;
		}
		final Attribute[] attrs = d.getAttributes();
		if (d instanceof final TypeDeclaration td) {
			return STRING_TYPE.equals(StrataSupportChecker.attributeString(attrs, StrataSupportChecker.ATTR_TYPE))
					&& td.getTypeParams().length == 0;
		}
		if (mStringTypesOf != unit) {
			mStringTypesOf = unit;
			mStringTypesCache = stringTypes(unit);
		}
		final Set<String> stringTypes = mStringTypesCache;
		if (d instanceof final FunctionDeclaration f) {
			final String op = StrataSupportChecker.attributeString(attrs, StrataSupportChecker.ATTR_OP);
			return op != null && isStringOperation(f, op, stringTypes);
		}
		if (d instanceof final ConstDeclaration c) {
			return StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_STRING)
					&& c.getVarList().getType() instanceof final NamedType nt && stringTypes.contains(nt.getName());
		}
		return false;
	}

	/** Whether applications of {@code rec} functions to non-ground arguments are over-approximated. */
	public boolean acceptsSymbolicRecApplications() {
		return mEnabled;
	}

	/** Whether an axiom with a datatype quantifier that the witness rule rejects is over-approximated. */
	public boolean acceptsDatatypeQuantifiersInAxioms() {
		return mEnabled;
	}

	/** The checker would reject {@code ax} for its datatype quantifiers, with these messages. */
	public void recordDatatypeAxiom(final Axiom ax, final List<String> messages) {
		if (!mEnabled) {
			throw new IllegalStateException("over-approximation is switched off");
		}
		mDatatypeAxiomMessages.put(ax, List.copyOf(messages));
	}

	private static Set<String> stringTypes(final Unit unit) {
		final Set<String> result = new HashSet<>();
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final TypeDeclaration td && td.getTypeParams().length == 0 && STRING_TYPE
					.equals(StrataSupportChecker.attributeString(td.getAttributes(), StrataSupportChecker.ATTR_TYPE))) {
				result.add(td.getIdentifier());
			}
		}
		return result;
	}

	private static boolean isStringOperation(final FunctionDeclaration f, final String op,
			final Set<String> stringTypes) {
		if (!STRING_OPERATION.matcher(op).matches() || f.getTypeParams().length > 0 || f.getBody() != null) {
			return false;
		}
		boolean mentionsString = isStringType(f.getOutParam().getType(), stringTypes);
		if (!mentionsString && !isPrimitive(f.getOutParam().getType())) {
			return false;
		}
		for (final VarList vl : f.getInParams()) {
			if (isStringType(vl.getType(), stringTypes)) {
				mentionsString = true;
			} else if (!isPrimitive(vl.getType())) {
				return false;
			}
		}
		return mentionsString;
	}

	private static boolean isStringType(final ASTType type, final Set<String> stringTypes) {
		return type instanceof final NamedType nt && stringTypes.contains(nt.getName())
				&& (nt.getTypeArgs() == null || nt.getTypeArgs().length == 0);
	}

	private static boolean isPrimitive(final ASTType type) {
		return type instanceof final PrimitiveType pt
				&& ("int".equals(pt.getName()) || "bool".equals(pt.getName()) || "real".equals(pt.getName()));
	}

	// ---------------------------------------------------------------- step 1: the datatype axioms

	/**
	 * Drops or keeps the recorded datatype axioms of the checked {@code unit}, and remembers them as reasons for the
	 * program-wide flag.
	 */
	public Unit dropAxioms(final Unit unit) {
		if (!mEnabled || mDatatypeAxiomMessages.isEmpty()) {
			return unit;
		}
		final List<Declaration> kept = new ArrayList<>();
		int found = 0;
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final Axiom ax && mDatatypeAxiomMessages.containsKey(ax)) {
				found++;
				final String what = mDatatypeAxioms == DatatypeAxioms.DROP ? "dropped" : "kept";
				mAxiomReasons.add(new Reason("an axiom with a datatype quantifier (" + what + ")", ax.getLocation()));
				log("datatype quantifier in an axiom, line " + ax.getLocation().getStartLine() + " of the Boogie program ("
						+ what + "): " + String.join("; ", mDatatypeAxiomMessages.get(ax)));
				if (mDatatypeAxioms == DatatypeAxioms.KEEP) {
					kept.add(d);
				}
			} else {
				kept.add(d);
			}
		}
		if (found != mDatatypeAxiomMessages.size()) {
			throw new IllegalStateException("The Strata support checker recorded " + mDatatypeAxiomMessages.size()
					+ " datatype axioms, but the unit contains " + found + " of them");
		}
		final Unit result = new Unit(unit.getLocation(), kept.toArray(new Declaration[kept.size()]));
		ModelUtils.copyAnnotations(unit, result);
		return result;
	}

	// ---------------------------------------------------------------- step 2: the flags

	/**
	 * Adds the facts about string literals and the markers to {@code unit}, the unit Ultimate gets. Locations are still
	 * those of the Boogie program; the markers carry the location of the statement or declaration they flag.
	 */
	public Unit mark(final Unit unit, final StrataSourceMap map) {
		if (!mEnabled) {
			return unit;
		}
		mMap = map;
		final Declaration[] decls = unit.getDeclarations();
		final Set<String> declared = new HashSet<>();
		final Map<String, FunctionDeclaration> bodies = new LinkedHashMap<>();
		final Map<String, List<ConstDeclaration>> literals = new LinkedHashMap<>();
		mStringTypes.addAll(stringTypes(unit));
		for (final Declaration d : decls) {
			final Attribute[] attrs = d.getAttributes();
			if (d instanceof final TypeDeclaration td) {
				declared.add(td.getIdentifier());
			} else if (d instanceof final ConstDeclaration c) {
				declared.addAll(List.of(c.getVarList().getIdentifiers()));
				mConstants.addAll(List.of(c.getVarList().getIdentifiers()));
				if (accepts(unit, c)) {
					literals.computeIfAbsent(((NamedType) c.getVarList().getType()).getName(), k -> new ArrayList<>())
							.add(c);
				}
			} else if (d instanceof final FunctionDeclaration f) {
				declared.add(f.getIdentifier());
				if (accepts(unit, f)) {
					mStringOperations.put(f.getIdentifier(),
							StrataSupportChecker.attributeString(attrs, StrataSupportChecker.ATTR_OP));
				}
				if (StrataSupportChecker.hasAttribute(attrs, StrataSupportChecker.ATTR_REC)) {
					mRecFunctions.add(f.getIdentifier());
				}
				if (f.getBody() != null) {
					bodies.put(f.getIdentifier(), f);
				}
			} else if (d instanceof final Procedure p) {
				declared.add(p.getIdentifier());
			} else if (d instanceof final VariableDeclaration v) {
				for (final VarList vl : v.getVariables()) {
					declared.addAll(List.of(vl.getIdentifiers()));
				}
			}
		}
		for (final String name : declared) {
			if (name.startsWith(PREFIX)) {
				throw new StrataExporterException("The Boogie program declares `" + name + "`, a name of the form that "
						+ "the over-approximation of the Strata plugin generates");
			}
		}
		computeFunctionReasons(bodies);

		final List<Declaration> result = new ArrayList<>();
		final List<Declaration> added = new ArrayList<>();
		addLiteralFacts(literals, added);

		// The program-wide reasons: datatype axioms, axioms that use over-approximated functions, and quantifiers over
		// types that mention strings.
		final List<Reason> programWide = new ArrayList<>(mAxiomReasons);
		for (final Declaration d : decls) {
			if (d instanceof final Axiom ax) {
				for (final String r : reasons(ax.getFormula())) {
					programWide.add(new Reason(r + " in an axiom", ax.getLocation()));
				}
			}
			programWide.addAll(stringQuantifiers(d));
		}
		final Map<String, Set<String>> contractReasons = new HashMap<>();
		for (final Declaration d : decls) {
			if (d instanceof final Procedure p && p.getSpecification() != null) {
				final Set<String> rs = new TreeSet<>();
				for (final Specification s : p.getSpecification()) {
					if (s instanceof final RequiresSpecification r) {
						rs.addAll(reasons(r.getFormula()));
					} else if (s instanceof final EnsuresSpecification e) {
						rs.addAll(reasons(e.getFormula()));
					}
				}
				if (!rs.isEmpty()) {
					contractReasons.merge(p.getIdentifier(), rs, (a, b) -> {
						a.addAll(b);
						return a;
					});
				}
			}
		}
		final Map<String, Reason> programWideByText = new LinkedHashMap<>();
		for (final Reason r : programWide) {
			programWideByText.putIfAbsent(r.text(), r);
		}
		for (final Reason r : programWideByText.values()) {
			log("program-wide: " + r.text() + " (Boogie line " + r.location().getStartLine() + ")");
		}

		for (final Declaration d : decls) {
			if (d instanceof final Procedure p && p.getBody() != null) {
				result.add(markProcedure(p, programWideByText.values(), contractReasons));
			} else {
				result.add(d);
			}
		}
		for (final Map.Entry<String, String> e : mMarkerFunctions.entrySet()) {
			added.add(markerDeclaration(unit.getLocation(), e.getValue(), e.getKey()));
		}
		result.addAll(0, added);
		final Unit marked = new Unit(unit.getLocation(), result.toArray(new Declaration[result.size()]));
		ModelUtils.copyAnnotations(unit, marked);
		return marked;
	}

	/** The marker statements inserted by {@link #mark}, which the backtranslation hides. */
	public List<Statement> getMarkers() {
		return Collections.unmodifiableList(mMarkers);
	}

	/**
	 * For each string type with at least two literals, an injective code: {@code $oa$strcode(lit_i) == i}. The exporter
	 * writes one constant per literal and type, so different constants are different strings.
	 */
	private void addLiteralFacts(final Map<String, List<ConstDeclaration>> literals, final List<Declaration> added) {
		int k = 0;
		for (final Map.Entry<String, List<ConstDeclaration>> e : literals.entrySet()) {
			final List<ConstDeclaration> lits = e.getValue();
			final Set<List<String>> values = new HashSet<>();
			for (final ConstDeclaration c : lits) {
				if (c.getVarList().getIdentifiers().length != 1 || !values.add(literalValue(c))) {
					throw new StrataExporterException("The Strata to Boogie exporter wrote string literals that are not "
							+ "one constant per literal (line " + c.getLocation().getStartLine() + ")");
				}
			}
			if (lits.size() < 2) {
				continue;
			}
			k++;
			final ILocation loc = lits.get(0).getLocation();
			final String code = PREFIX + "strcode" + (k == 1 ? "" : String.valueOf(k));
			added.add(new FunctionDeclaration(loc, new Attribute[0], code, new String[0],
					new VarList[] { new VarList(loc, new String[] { "s" }, new NamedType(loc, e.getKey(), new ASTType[0])) },
					new VarList(loc, new String[0], new PrimitiveType(loc, "int"))));
			for (int i = 0; i < lits.size(); i++) {
				final ConstDeclaration c = lits.get(i);
				final ILocation cl = c.getLocation();
				final Expression app = new FunctionApplication(cl, code,
						new Expression[] { new IdentifierExpression(cl, c.getVarList().getIdentifiers()[0]) });
				added.add(new Axiom(cl, new Attribute[0], new BinaryExpression(cl, BinaryExpression.Operator.COMPEQ, app,
						new IntegerLiteral(cl, String.valueOf(i)))));
			}
		}
	}

	private static List<String> literalValue(final ConstDeclaration c) {
		final List<String> values = new ArrayList<>();
		for (final Attribute a : c.getAttributes()) {
			if (a instanceof final NamedAttribute na && StrataSupportChecker.ATTR_STRING.equals(na.getName())) {
				for (final Expression v : na.getValues()) {
					values.add(v instanceof final StringLiteral s ? "s" + s.getValue()
							: v instanceof final IntegerLiteral i ? i.getValue() : String.valueOf(v));
				}
			}
		}
		return values;
	}

	// ---------------------------------------------------------------- what uses an over-approximation

	/** The reasons of each function with a body: those of its body, transitively through the functions it applies. */
	private void computeFunctionReasons(final Map<String, FunctionDeclaration> bodies) {
		final Map<String, Set<String>> direct = new HashMap<>();
		final Map<String, Set<String>> calls = new HashMap<>();
		for (final FunctionDeclaration f : bodies.values()) {
			final Set<String> rs = new TreeSet<>();
			final Set<String> cs = new HashSet<>();
			scan(f.getBody(), rs, cs, bodies.keySet());
			direct.put(f.getIdentifier(), rs);
			calls.put(f.getIdentifier(), cs);
		}
		for (final String f : bodies.keySet()) {
			final Set<String> rs = new TreeSet<>();
			final Set<String> seen = new HashSet<>();
			final List<String> work = new ArrayList<>(List.of(f));
			while (!work.isEmpty()) {
				final String g = work.remove(work.size() - 1);
				if (seen.add(g)) {
					rs.addAll(direct.get(g));
					work.addAll(calls.get(g));
				}
			}
			mFunctionReasons.put(f, rs);
		}
	}

	/**
	 * The reasons why {@code node} uses an over-approximation: a string operation, a {@code rec} function applied to
	 * arguments that are not ground, or a function whose body does.
	 */
	private Set<String> reasons(final BoogieASTNode node) {
		final Set<String> rs = new TreeSet<>();
		if (node == null) {
			return rs;
		}
		final Set<String> calls = new HashSet<>();
		scan(node, rs, calls, mFunctionReasons.keySet());
		for (final String g : calls) {
			rs.addAll(mFunctionReasons.get(g));
		}
		return rs;
	}

	private void scan(final BoogieASTNode node, final Set<String> reasons, final Set<String> calls,
			final Set<String> withBody) {
		node.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				final String id = app.getIdentifier();
				final String op = mStringOperations.get(id);
				if (op != null) {
					reasons.add("string operation " + op);
				} else if (mRecFunctions.contains(id) && !isGround(app.getArguments())) {
					reasons.add("rec function " + strataName(id) + " applied to non-ground arguments");
				} else if (withBody.contains(id)) {
					calls.add(id);
				}
				return true;
			}
		});
	}

	/** As {@code StrataSupportChecker}: no variable, only literals, constants and function applications. */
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

	/** The quantifiers in {@code d} over a type that mentions strings, as program-wide reasons. */
	private List<Reason> stringQuantifiers(final Declaration d) {
		final List<Reason> result = new ArrayList<>();
		if (mStringTypes.isEmpty()) {
			return result;
		}
		d.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final QuantifierExpression q) {
				for (final VarList vl : q.getParameters()) {
					if (mentionsString(vl.getType())) {
						result.add(new Reason("a quantifier over strings", q.getLocation()));
						break;
					}
				}
				return true;
			}
		});
		return result;
	}

	private boolean mentionsString(final ASTType type) {
		if (type instanceof final NamedType nt) {
			if (mStringTypes.contains(nt.getName())) {
				return true;
			}
			if (nt.getTypeArgs() != null) {
				for (final ASTType a : nt.getTypeArgs()) {
					if (mentionsString(a)) {
						return true;
					}
				}
			}
			return false;
		}
		if (type instanceof final ArrayType at) {
			if (mentionsString(at.getValueType())) {
				return true;
			}
			for (final ASTType i : at.getIndexTypes()) {
				if (mentionsString(i)) {
					return true;
				}
			}
		}
		return false;
	}

	// ---------------------------------------------------------------- inserting the markers

	private Procedure markProcedure(final Procedure p, final Iterable<Reason> programWide,
			final Map<String, Set<String>> contractReasons) {
		final Body body = p.getBody();
		final List<Statement> block = markBlock(body.getBlock(), contractReasons);
		final ILocation start = block.isEmpty() ? body.getLocation() : block.get(0).getLocation();
		final List<Reason> entry = new ArrayList<>();
		for (final Reason r : programWide) {
			entry.add(r);
		}
		for (final String r : contractReasons.getOrDefault(p.getIdentifier(), Set.of())) {
			entry.add(new Reason(r + " in the contract of the procedure", p.getLocation()));
		}
		if (!entry.isEmpty()) {
			block.add(0, marker(start, entry));
		}
		final Body newBody = new Body(body.getLocation(), body.getLocalVars(), block.toArray(new Statement[0]));
		ModelUtils.copyAnnotations(body, newBody);
		final Procedure result = new Procedure(p.getLocation(), p.getAttributes(), p.getIdentifier(), p.getTypeParams(),
				p.getInParams(), p.getOutParams(), p.getSpecification(), newBody);
		ModelUtils.copyAnnotations(p, result);
		return result;
	}

	private List<Statement> markBlock(final Statement[] statements, final Map<String, Set<String>> contractReasons) {
		final List<Statement> result = new ArrayList<>();
		for (final Statement s : statements) {
			final Set<String> rs;
			final Statement replacement;
			if (s instanceof final IfStatement is) {
				rs = reasons(is.getCondition());
				replacement = new IfStatement(is.getLocation(), is.getCondition(),
						markBlock(is.getThenPart(), contractReasons).toArray(new Statement[0]),
						is.getElsePart() == null ? null
								: markBlock(is.getElsePart(), contractReasons).toArray(new Statement[0]));
				ModelUtils.copyAnnotations(is, replacement);
			} else if (s instanceof final WhileStatement ws) {
				rs = reasons(ws.getCondition());
				for (final LoopInvariantSpecification inv : ws.getInvariants()) {
					rs.addAll(reasons(inv.getFormula()));
				}
				replacement = new WhileStatement(ws.getLocation(), ws.getCondition(), ws.getInvariants(),
						markBlock(ws.getBody(), contractReasons).toArray(new Statement[0]));
				ModelUtils.copyAnnotations(ws, replacement);
			} else {
				rs = reasons(s);
				if (s instanceof final CallStatement cs) {
					rs.addAll(contractReasons.getOrDefault(cs.getMethodName(), Set.of()));
				}
				replacement = s;
			}
			if (!rs.isEmpty()) {
				final List<Reason> reasons = new ArrayList<>();
				for (final String r : rs) {
					reasons.add(new Reason(r, s.getLocation()));
				}
				result.add(marker(s.getLocation(), reasons));
			}
			result.add(replacement);
		}
		return result;
	}

	/** {@code assume $oa$1() && ... && $oa$k();}, one application per reason, at the reason's location. */
	private Statement marker(final ILocation loc, final List<Reason> reasons) {
		Expression formula = null;
		for (final Reason r : reasons) {
			final String fn = mMarkerFunctions.computeIfAbsent(r.text(), k -> PREFIX + (mMarkerFunctions.size() + 1));
			final Expression app = new FunctionApplication(r.location(), fn, new Expression[0]);
			formula = formula == null ? app : new BinaryExpression(loc, BinaryExpression.Operator.LOGICAND, formula, app);
		}
		final AssumeStatement result = new AssumeStatement(loc, formula);
		mMarkers.add(result);
		return result;
	}

	private static FunctionDeclaration markerDeclaration(final ILocation loc, final String name, final String reason) {
		final Attribute attr = new NamedAttribute(loc, ATTR_OVERAPPROXIMATION,
				new Expression[] { new StringLiteral(loc, reason) });
		return new FunctionDeclaration(loc, new Attribute[] { attr }, name, new String[0], new VarList[0],
				new VarList(loc, new String[0], new PrimitiveType(loc, "bool")));
	}

	// ---------------------------------------------------------------- helpers

	private String strataName(final String boogieName) {
		final NameInfo info = mMap == null ? null : mMap.getGlobals().get(boogieName);
		return info == null ? boogieName : info.name();
	}

	private void log(final String message) {
		if (mLogger != null) {
			mLogger.warn("Over-approximation: " + message);
		}
	}

	/** For tests and logs: the texts of the reasons, in the order of their marker functions. */
	public Set<String> getReasonTexts() {
		return new LinkedHashSet<>(mMarkerFunctions.keySet());
	}
}
