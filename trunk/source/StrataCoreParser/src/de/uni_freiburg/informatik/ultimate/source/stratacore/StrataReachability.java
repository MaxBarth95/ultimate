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
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.ast.AssertStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssumeStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.CallStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ConstDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.EnsuresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.RequiresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Specification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.core.lib.results.GenericResult;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity.Severity;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;

/**
 * Drops the declarations of the exporter's Boogie that the program does not reach, so that only what the program
 * reaches is checked for support (docs/strata-frontend/pruning.md).
 *
 * The front ends of Strata (Laurel, Python, Solidity) write large preludes; a program uses a few of their
 * declarations, and without this step the plugin rejects the whole program for an unsupported declaration it never
 * uses. The roots are what Ultimate verifies:
 * <ul>
 * <li>every procedure with a body that has a check: an {@code assert}, a non-free {@code ensures} or loop invariant, a
 * call of a procedure with a non-free {@code requires}, or a {@code cover}. A procedure without a check has nothing to
 * verify, in Ultimate and in Strata, so dropping it changes no verdict; it is kept if a kept procedure calls it;</li>
 * <li>every axiom that mentions no declared name.</li>
 * </ul>
 * A kept declaration reaches what it mentions: functions, constants and global variables, types (also inside other
 * types and signatures), called procedures. A datatype is one unit: its type, constructors, testers, selectors,
 * {@code D$tag} and {@code D$size} are kept together. An axiom is kept as soon as it mentions anything kept, and then
 * reaches everything it mentions, so that an axiom can constrain a kept function through another one, or a kept type.
 * The definitions of lambdas and {@code rec} functions ({@code strata_lambda_def}, {@code strata_rec_def},
 * {@code strata_rec_value}, {@code strata_rec_no_value}) are kept exactly when the function they define is kept.
 *
 * Afterwards no dropped axiom mentions a kept function, constant or type; they share only Boogie's built-in types. A
 * model of the kept declarations therefore extends to the dropped ones, provided the dropped axioms have a model at
 * all: that is the one assumption, and {@link Result#droppedAxioms()} lets the caller state it.
 */
public final class StrataReachability {

	private static final String TYPE = "T:";
	private static final String FUNCTION = "F:";
	private static final String VARIABLE = "V:";
	private static final String PROCEDURE = "P:";

	/**
	 * The pruned unit and what was dropped.
	 *
	 * @param unit
	 *            the unit with the kept declarations, in their order
	 * @param droppedDeclarations
	 *            the number of dropped declarations, axioms included
	 * @param droppedAxioms
	 *            the number of dropped axioms, other than the definitions of dropped lambdas and {@code rec} functions
	 * @param droppedProcedures
	 *            the Boogie names of the dropped procedures with a body; none of them has a check
	 */
	public record Result(Unit unit, int droppedDeclarations, int droppedAxioms, List<String> droppedProcedures) {
	}

	private final Declaration[] mDecls;
	/** For each key, the declarations that define it. */
	private final Map<String, List<Integer>> mOwners = new HashMap<>();
	/** For each declaration, the declarations kept with it (a datatype, a procedure and its implementation). */
	private final Map<Integer, List<Integer>> mGroups = new HashMap<>();
	/** For each declaration, the keys it mentions. */
	private final List<Set<String>> mUses = new ArrayList<>();
	/** For a definitional axiom, the key of the function it defines. */
	private final Map<Integer, String> mDefines = new HashMap<>();

	private StrataReachability(final Unit unit) {
		mDecls = unit.getDeclarations();
	}

	/**
	 * Prunes {@code unit} ({@link #prune}), expands its quantifiers over simple datatypes where that is exact
	 * ({@link StrataDatatypeQuantifiers}), and inlines the functions whose body still has a quantifier over a datatype
	 * ({@link StrataFunctionInliner}). What was dropped is logged; if axioms were dropped, an info result states
	 * that a counterexample assumes they have a model.
	 *
	 * @throws StrataExporterException
	 *             if a datatype does not have the exporter's form
	 */
	public static Unit pruneAndExpand(final Unit unit, final StrataSourceMap map,
			final IUltimateServiceProvider services, final ILogger logger) {
		final Result pruned = prune(unit);
		if (pruned.droppedDeclarations() > 0) {
			logger.info("Dropped " + pruned.droppedDeclarations() + " of " + unit.getDeclarations().length
					+ " declarations that the program does not reach, " + pruned.droppedAxioms() + " of them axioms and "
					+ pruned.droppedProcedures().size() + " procedures without checks " + pruned.droppedProcedures());
		}
		if (pruned.droppedAxioms() > 0) {
			services.getResultService().reportResult(Activator.PLUGIN_ID, new GenericResult(Activator.PLUGIN_ID,
					"Dropped " + pruned.droppedAxioms() + " axioms the program does not reach",
					"The plugin dropped " + pruned.droppedAxioms() + " axioms that mention no function, constant or "
							+ "type the program reaches. They cannot constrain what the program reaches, so verdicts "
							+ "are unchanged, provided the dropped axioms have a model at all; if they contradict each "
							+ "other, every check holds vacuously in Strata (docs/strata-frontend/pruning.md).",
					Severity.INFO));
		}
		final StrataDatatypeQuantifiers.Result expanded = StrataDatatypeQuantifiers.expand(pruned.unit(), map);
		if (expanded.expandedVariables() > 0) {
			logger.info("Expanded " + expanded.expandedVariables()
					+ " quantified variables of datatypes without recursion into their constructors");
		}
		final StrataFunctionInliner.Result inlined = StrataFunctionInliner.inline(expanded.unit());
		if (!inlined.inlined().isEmpty()) {
			logger.info("Inlined " + inlined.inlined().size()
					+ " functions whose body has a quantifier over a datatype " + inlined.inlined());
		}
		return inlined.unit();
	}

	/**
	 * @return {@code unit} without the declarations it does not reach; see the class comment
	 */
	public static Result prune(final Unit unit) {
		return new StrataReachability(unit).run(unit);
	}

	private Result run(final Unit unit) {
		collectOwners();
		for (final Declaration d : mDecls) {
			mUses.add(usesOf(d));
		}
		collectDefinitions();

		final boolean[] kept = new boolean[mDecls.length];
		final Deque<Integer> worklist = new ArrayDeque<>();
		final Set<String> requiringProcedures = proceduresWithRequires();
		final Set<String> checkedProcedures = proceduresWithChecks(requiringProcedures);
		for (int i = 0; i < mDecls.length; i++) {
			final Declaration d = mDecls[i];
			if (d instanceof final Procedure p && checkedProcedures.contains(p.getIdentifier())
					|| d instanceof Axiom && !mDefines.containsKey(i) && mentionsNoDeclaration(i)) {
				worklist.add(i);
			}
		}
		// Reach from the roots; then keep the axioms that mention something kept, and reach from them; repeat.
		boolean changed = true;
		while (changed) {
			while (!worklist.isEmpty()) {
				final int i = worklist.pop();
				for (final int j : mGroups.getOrDefault(i, List.of(i))) {
					if (!kept[j]) {
						kept[j] = true;
						for (final String key : mUses.get(j)) {
							worklist.addAll(mOwners.getOrDefault(key, List.of()));
						}
					}
				}
			}
			changed = false;
			for (int i = 0; i < mDecls.length; i++) {
				if (kept[i] || !(mDecls[i] instanceof Axiom)) {
					continue;
				}
				final boolean keep;
				if (mDefines.containsKey(i)) {
					keep = isKept(mDefines.get(i), kept);
				} else {
					keep = mUses.get(i).stream().anyMatch(key -> isKept(key, kept));
				}
				if (keep) {
					worklist.add(i);
					changed = true;
				}
			}
		}

		final List<Declaration> result = new ArrayList<>();
		int droppedAxioms = 0;
		final List<String> droppedProcedures = new ArrayList<>();
		for (int i = 0; i < mDecls.length; i++) {
			if (kept[i]) {
				result.add(mDecls[i]);
			} else if (mDecls[i] instanceof Axiom && !mDefines.containsKey(i)) {
				droppedAxioms++;
			} else if (mDecls[i] instanceof final Procedure p && p.getBody() != null) {
				droppedProcedures.add(p.getIdentifier());
			}
		}
		if (result.size() == mDecls.length) {
			return new Result(unit, 0, 0, List.of());
		}
		final Unit pruned = new Unit(unit.getLocation(), result.toArray(new Declaration[result.size()]));
		ModelUtils.copyAnnotations(unit, pruned);
		return new Result(pruned, mDecls.length - result.size(), droppedAxioms, droppedProcedures);
	}

	private boolean isKept(final String key, final boolean[] kept) {
		for (final int owner : mOwners.getOrDefault(key, List.of())) {
			if (kept[owner]) {
				return true;
			}
		}
		return false;
	}

	private boolean mentionsNoDeclaration(final int axiom) {
		return mUses.get(axiom).stream().noneMatch(mOwners::containsKey);
	}

	// ---------------------------------------------------------------- what each declaration defines

	private void collectOwners() {
		final Map<String, List<Integer>> datatypeMembers = new HashMap<>();
		final Map<String, List<Integer>> procedures = new HashMap<>();
		final Set<String> datatypes = new HashSet<>();
		for (final Declaration d : mDecls) {
			if (d instanceof final TypeDeclaration td
					&& StrataSupportChecker.hasAttribute(td.getAttributes(), StrataSupportChecker.ATTR_DATATYPE)) {
				datatypes.add(td.getIdentifier());
			}
		}
		for (int i = 0; i < mDecls.length; i++) {
			final Declaration d = mDecls[i];
			if (d instanceof final TypeDeclaration td) {
				own(TYPE + td.getIdentifier(), i);
				if (datatypes.contains(td.getIdentifier())) {
					datatypeMembers.computeIfAbsent(td.getIdentifier(), k -> new ArrayList<>()).add(i);
				}
			} else if (d instanceof final ConstDeclaration cd) {
				for (final String id : cd.getVarList().getIdentifiers()) {
					own(VARIABLE + id, i);
				}
				final String dt = datatypeOfMember(d, datatypes);
				if (dt != null) {
					datatypeMembers.computeIfAbsent(dt, k -> new ArrayList<>()).add(i);
				}
			} else if (d instanceof final VariableDeclaration vd) {
				for (final VarList vl : vd.getVariables()) {
					for (final String id : vl.getIdentifiers()) {
						own(VARIABLE + id, i);
					}
				}
			} else if (d instanceof final FunctionDeclaration f) {
				own(FUNCTION + f.getIdentifier(), i);
				final String dt = datatypeOfMember(d, datatypes);
				if (dt != null) {
					datatypeMembers.computeIfAbsent(dt, k -> new ArrayList<>()).add(i);
				}
			} else if (d instanceof final Procedure p) {
				own(PROCEDURE + p.getIdentifier(), i);
				procedures.computeIfAbsent(p.getIdentifier(), k -> new ArrayList<>()).add(i);
			}
		}
		for (final List<Integer> group : datatypeMembers.values()) {
			for (final int i : group) {
				mGroups.put(i, group);
			}
		}
		for (final List<Integer> group : procedures.values()) {
			if (group.size() > 1) {
				for (final int i : group) {
					mGroups.put(i, group);
				}
			}
		}
	}

	private void own(final String key, final int decl) {
		mOwners.computeIfAbsent(key, k -> new ArrayList<>()).add(decl);
	}

	/**
	 * The datatype {@code d} belongs to, or null: a constructor ({@code strata_constructor}, a constant or a function
	 * of the datatype), a tester or selector ({@code strata_tester}, {@code strata_selector}, on the datatype), or the
	 * exporter's {@code D$tag} and {@code D$size}.
	 */
	private static String datatypeOfMember(final Declaration d, final Set<String> datatypes) {
		final boolean constructor =
				StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_CONSTRUCTOR);
		if (d instanceof final ConstDeclaration cd) {
			return constructor ? namedType(cd.getVarList(), datatypes) : null;
		}
		final FunctionDeclaration f = (FunctionDeclaration) d;
		if (constructor) {
			return namedType(f.getOutParam(), datatypes);
		}
		final VarList[] in = f.getInParams();
		final boolean testerOrSelector =
				StrataSupportChecker.hasAttribute(d.getAttributes(), StrataDatatypeQuantifiers.ATTR_TESTER)
						|| StrataSupportChecker.hasAttribute(d.getAttributes(), StrataDatatypeQuantifiers.ATTR_SELECTOR);
		if (testerOrSelector && in.length == 1) {
			return namedType(in[0], datatypes);
		}
		for (final String suffix : StrataDatatypeQuantifiers.DATATYPE_FUNCTION_SUFFIXES) {
			final String name = f.getIdentifier();
			if (name.endsWith(suffix) && datatypes.contains(name.substring(0, name.length() - suffix.length()))
					&& in.length == 1 && name.substring(0, name.length() - suffix.length())
							.equals(namedType(in[0], datatypes))) {
				return name.substring(0, name.length() - suffix.length());
			}
		}
		return null;
	}

	private static String namedType(final VarList vl, final Set<String> datatypes) {
		if (vl != null && vl.getType() instanceof final NamedType nt && datatypes.contains(nt.getName())) {
			return nt.getName();
		}
		return null;
	}

	/**
	 * The definitional axioms: of a lifted lambda, and of a {@code rec} function (its definition, ground values and
	 * values not computed). Each is kept exactly when the function it defines is.
	 */
	private void collectDefinitions() {
		for (int i = 0; i < mDecls.length; i++) {
			if (!(mDecls[i] instanceof final Axiom ax)) {
				continue;
			}
			String defined = StrataSupportChecker.attributeString(ax.getAttributes(),
					StrataSupportChecker.ATTR_LAMBDA_DEF);
			if (defined == null) {
				defined = StrataSupportChecker.attributeString(ax.getAttributes(), StrataSupportChecker.ATTR_REC_DEF);
			}
			if (defined == null && (StrataSupportChecker.hasAttribute(ax.getAttributes(),
					StrataSupportChecker.ATTR_REC_VALUE)
					|| StrataSupportChecker.hasAttribute(ax.getAttributes(), StrataSupportChecker.ATTR_REC_NO_VALUE))) {
				defined = definedFunction(ax.getFormula());
			}
			if (defined != null && !defined.isEmpty() && mOwners.containsKey(FUNCTION + defined)) {
				mDefines.put(i, FUNCTION + defined);
			}
		}
	}

	/** The function {@code f} of {@code f(c̄) == v}, or null. */
	private static String definedFunction(final Expression formula) {
		if (formula instanceof final BinaryExpression eq && eq.getOperator() == BinaryExpression.Operator.COMPEQ
				&& eq.getLeft() instanceof final FunctionApplication app) {
			return app.getIdentifier();
		}
		return null;
	}

	// ---------------------------------------------------------------- what each declaration mentions

	private static Set<String> usesOf(final Declaration d) {
		final Set<String> uses = new LinkedHashSet<>();
		d.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final FunctionApplication app) {
				uses.add(FUNCTION + app.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final IdentifierExpression id) {
				uses.add(VARIABLE + id.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final VariableLHS lhs) {
				uses.add(VARIABLE + lhs.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final NamedType t) {
				uses.add(TYPE + t.getName());
				return true;
			}

			@Override
			public boolean visit(final CallStatement call) {
				uses.add(PROCEDURE + call.getMethodName());
				return true;
			}
		});
		return uses;
	}

	// ---------------------------------------------------------------- roots

	/** The procedures with a non-free {@code requires}, which each call checks. */
	private Set<String> proceduresWithRequires() {
		final Set<String> result = new HashSet<>();
		for (final Declaration d : mDecls) {
			if (d instanceof final Procedure p && p.getSpecification() != null) {
				for (final Specification s : p.getSpecification()) {
					if (s instanceof RequiresSpecification && !s.isFree()) {
						result.add(p.getIdentifier());
					}
				}
			}
		}
		return result;
	}

	/**
	 * The procedures with a body that has a check: an {@code assert}, a non-free {@code ensures} or loop invariant, a
	 * call of a procedure in {@code requiring}, or a {@code cover} (which the support checker rejects).
	 */
	private Set<String> proceduresWithChecks(final Set<String> requiring) {
		final Set<String> withBody = new HashSet<>();
		final Set<String> withChecks = new HashSet<>();
		for (final Declaration d : mDecls) {
			if (!(d instanceof final Procedure p)) {
				continue;
			}
			if (p.getBody() != null) {
				withBody.add(p.getIdentifier());
				if (hasCheck(p, requiring)) {
					withChecks.add(p.getIdentifier());
				}
			}
			if (p.getSpecification() != null) {
				for (final Specification s : p.getSpecification()) {
					if (s instanceof EnsuresSpecification && !s.isFree()) {
						withChecks.add(p.getIdentifier());
					}
				}
			}
		}
		withChecks.retainAll(withBody);
		return withChecks;
	}

	private static boolean hasCheck(final Procedure p, final Set<String> requiring) {
		final boolean[] found = { false };
		p.getBody().accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final AssertStatement s) {
				found[0] = true;
				return false;
			}

			@Override
			public boolean visit(final AssumeStatement s) {
				if (StrataSupportChecker.hasAttribute(s.getAttributes(), StrataSupportChecker.ATTR_COVER)) {
					found[0] = true;
				}
				return false;
			}

			@Override
			public boolean visit(final LoopInvariantSpecification inv) {
				if (!inv.isFree()) {
					found[0] = true;
				}
				return false;
			}

			@Override
			public boolean visit(final CallStatement call) {
				if (requiring.contains(call.getMethodName())) {
					found[0] = true;
				}
				return false;
			}

			@Override
			public boolean visit(final QuantifierExpression q) {
				return false;
			}
		});
		return found[0];
	}
}
