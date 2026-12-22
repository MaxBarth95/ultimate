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
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiConsumer;
import java.util.function.Function;

import de.uni_freiburg.informatik.ultimate.boogie.ast.AssumeStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Attribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Axiom;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BinaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Body;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.CallStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ConstDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GeneratedBoogieAstVisitor;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.PrimitiveType;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.TypeDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;

/**
 * Gives Strata's axioms their Strata scope in Boogie.
 *
 * Strata applies an {@code axiom} or {@code distinct} only to the procedures and lemmas declared after it: their
 * obligations assume the axioms declared before them ({@code ProgramEval.lean}, {@code eval}). Boogie applies every
 * axiom everywhere, so a procedure declared before an axiom could use it, and an axiom that is false, or that bounds
 * a type, could make the earlier procedure's checks hold (a false SAFE). This class therefore guards each Strata
 * axiom ({@code {:strata_axiom}}, {@code {:strata_distinct}}) that follows a procedure with a body (which includes
 * lemmas and the checks Strata generates) by a fresh Boolean constant {@code g}, as {@code axiom g ==> F}, and starts
 * each procedure with a body declared after it with {@code assume g}. An execution that starts in an earlier
 * procedure leaves {@code g} free, and {@code g = false} satisfies the guarded axiom whatever {@code F} says; an
 * execution that starts in a later procedure has {@code F}. An axiom that follows only bodyless procedures is left as
 * it is, since no obligation comes before it. A program without such an axiom is not changed.
 *
 * The {@code assume} is executed also when the procedure is called. Ultimate enters the callee's body, so a call from
 * a procedure declared before the axiom to one with a body declared after it would bring the axiom into the earlier
 * procedure's executions. Strata allows such calls (it uses the callee's contract); they are rejected
 * ({@link #rejectCallsAcross}). A call the other way round runs the earlier callee with more axioms, which only
 * removes executions that the callee's own entry still has.
 *
 * See {@code docs/strata-frontend/AXIOM-SCOPE.md}.
 */
public final class StrataAxiomScope {

	/**
	 * The prefix of the guard constants. The exporter writes a {@code $} in a Strata name as {@code $24}, and its own
	 * names do not start so; {@link #encode} still checks that the name is unused.
	 */
	private static final String GUARD_PREFIX = "$axiom_scope$";

	/**
	 * The result of {@link #encode}: the unit, and the {@code assume} statements this class added, which have no
	 * Strata counterpart.
	 */
	public record Scoped(Unit unit, Set<Statement> generated) {
	}

	private StrataAxiomScope() {
		// utility class
	}

	/**
	 * Whether {@code d} is an axiom with Strata's scope rule: one written for a Strata {@code axiom} or
	 * {@code distinct}. The exporter's own axioms (the values of constants, datatype facts, values of {@code rec}
	 * functions, the definitions of lambdas) are facts of every Strata model and stay global.
	 */
	private static boolean isScoped(final Declaration d) {
		return d instanceof Axiom && (StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_AXIOM)
				|| StrataSupportChecker.hasAttribute(d.getAttributes(), StrataSupportChecker.ATTR_DISTINCT));
	}

	private static boolean hasBody(final Declaration d) {
		return d instanceof Procedure && ((Procedure) d).getBody() != null;
	}

	/**
	 * The positions of the scoped axioms that follow a procedure with a body.
	 */
	private static List<Integer> lateAxioms(final List<Declaration> decls) {
		final List<Integer> result = new ArrayList<>();
		boolean seenBody = false;
		for (int i = 0; i < decls.size(); i++) {
			final Declaration d = decls.get(i);
			if (hasBody(d)) {
				seenBody = true;
			} else if (seenBody && isScoped(d)) {
				result.add(i);
			}
		}
		return result;
	}

	/**
	 * Reports, for each procedure with a body declared before a late axiom (one after a procedure with a body), each
	 * procedure with a body declared after that axiom that it calls, directly or through other procedures with a
	 * body. Ultimate would run the later callee's {@code assume} of the axiom inside the earlier procedure.
	 *
	 * @param reject
	 *            called with the message and the axiom, for each pair of procedures
	 * @param describe
	 *            a procedure's description for messages, e.g., "procedure `P`, line 3"
	 */
	public static void rejectCallsAcross(final List<Declaration> decls, final BiConsumer<String, BoogieASTNode> reject,
			final Function<Procedure, String> describe) {
		final List<Integer> late = lateAxioms(decls);
		if (late.isEmpty()) {
			return;
		}
		final Map<String, Integer> position = new HashMap<>();
		final Map<String, Procedure> bodies = new LinkedHashMap<>();
		for (int i = 0; i < decls.size(); i++) {
			if (hasBody(decls.get(i))) {
				final Procedure p = (Procedure) decls.get(i);
				if (bodies.put(p.getIdentifier(), p) != null) {
					throw new StrataExporterException(
							"The Strata to Boogie exporter wrote two bodies for the procedure " + p.getIdentifier());
				}
				position.put(p.getIdentifier(), i);
			}
		}
		final int lastLate = late.get(late.size() - 1);
		for (final Procedure caller : bodies.values()) {
			final int callerPos = position.get(caller.getIdentifier());
			if (callerPos > lastLate) {
				continue;
			}
			// the first late axiom after the caller; every callee declared after it is across an axiom
			final int firstAxiomAfter = late.stream().filter(a -> a > callerPos).findFirst().orElseThrow();
			for (final String callee : reachableBodies(caller, bodies)) {
				if (position.get(callee) > firstAxiomAfter) {
					reject.accept("unsupported: call from " + describe.apply(caller) + " to "
							+ describe.apply(bodies.get(callee)) + ", across this axiom: Strata does not apply the "
							+ "axiom to the caller and uses the callee's contract, while Ultimate runs the callee's "
							+ "body, where the axiom holds", decls.get(firstAxiomAfter));
				}
			}
		}
	}

	/** The procedures with a body that {@code proc} calls, directly or through other procedures with a body. */
	private static Set<String> reachableBodies(final Procedure proc, final Map<String, Procedure> bodies) {
		final Set<String> reached = new LinkedHashSet<>();
		final Deque<Procedure> worklist = new ArrayDeque<>();
		worklist.push(proc);
		while (!worklist.isEmpty()) {
			final Procedure current = worklist.pop();
			current.getBody().accept(new GeneratedBoogieAstVisitor() {
				@Override
				public boolean visit(final CallStatement call) {
					final Procedure callee = bodies.get(call.getMethodName());
					if (callee != null && reached.add(callee.getIdentifier())) {
						worklist.push(callee);
					}
					return true;
				}
			});
		}
		return reached;
	}

	/**
	 * Guards each axiom with Strata's scope rule that follows a procedure with a body, and assumes the guards at the
	 * start of every later procedure with a body. Returns {@code unit} itself if there is no such axiom.
	 */
	public static Scoped encode(final Unit unit) {
		final List<Declaration> decls = List.of(unit.getDeclarations());
		final List<Integer> late = lateAxioms(decls);
		if (late.isEmpty()) {
			return new Scoped(unit, Collections.emptySet());
		}
		final Set<String> names = declaredNames(unit);
		final Set<Statement> generated = Collections.newSetFromMap(new IdentityHashMap<>());
		final List<Declaration> result = new ArrayList<>();
		final List<String> guards = new ArrayList<>();
		int next = 0;
		for (int i = 0; i < decls.size(); i++) {
			final Declaration d = decls.get(i);
			if (next < late.size() && late.get(next) == i) {
				next++;
				final Axiom ax = (Axiom) d;
				final String guard = GUARD_PREFIX + next;
				if (names.contains(guard)) {
					throw new StrataExporterException("The name " + guard
							+ " for the scope of an axiom is already used in the output of the Strata to Boogie exporter");
				}
				guards.add(guard);
				final ILocation loc = ax.getLocation();
				final ConstDeclaration constant = new ConstDeclaration(loc, new Attribute[0], false,
						new VarList(loc, new String[] { guard }, new PrimitiveType(loc, "bool")), null, false);
				final Axiom guarded = new Axiom(loc, ax.getAttributes(), new BinaryExpression(loc,
						BinaryExpression.Operator.LOGICIMPLIES, new IdentifierExpression(loc, guard), ax.getFormula()));
				ModelUtils.copyAnnotations(ax, guarded);
				result.add(constant);
				result.add(guarded);
			} else if (hasBody(d) && !guards.isEmpty()) {
				final Procedure proc = (Procedure) d;
				final AssumeStatement assume = assumeGuards(proc.getLocation(), guards);
				generated.add(assume);
				final Body body = proc.getBody();
				final Statement[] stmts = new Statement[body.getBlock().length + 1];
				stmts[0] = assume;
				System.arraycopy(body.getBlock(), 0, stmts, 1, body.getBlock().length);
				final Body newBody = new Body(body.getLocation(), body.getLocalVars(), stmts);
				ModelUtils.copyAnnotations(body, newBody);
				final Procedure newProc = new Procedure(proc.getLocation(), proc.getAttributes(), proc.getIdentifier(),
						proc.getTypeParams(), proc.getInParams(), proc.getOutParams(), proc.getSpecification(), newBody);
				ModelUtils.copyAnnotations(proc, newProc);
				result.add(newProc);
			} else {
				result.add(d);
			}
		}
		final Unit scoped = new Unit(unit.getLocation(), result.toArray(new Declaration[result.size()]));
		ModelUtils.copyAnnotations(unit, scoped);
		return new Scoped(scoped, generated);
	}

	private static AssumeStatement assumeGuards(final ILocation loc, final List<String> guards) {
		Expression conjunction = null;
		for (final String g : guards) {
			final Expression id = new IdentifierExpression(loc, g);
			conjunction = conjunction == null ? id
					: new BinaryExpression(loc, BinaryExpression.Operator.LOGICAND, conjunction, id);
		}
		return new AssumeStatement(loc, conjunction);
	}

	/** Every name the unit declares: types, constants, functions, procedures, variables, parameters, locals. */
	private static Set<String> declaredNames(final Unit unit) {
		final Set<String> names = new HashSet<>();
		unit.accept(new GeneratedBoogieAstVisitor() {
			@Override
			public boolean visit(final VarList vl) {
				names.addAll(List.of(vl.getIdentifiers()));
				return true;
			}

			@Override
			public boolean visit(final FunctionDeclaration f) {
				names.add(f.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final Procedure p) {
				names.add(p.getIdentifier());
				return true;
			}

			@Override
			public boolean visit(final TypeDeclaration t) {
				names.add(t.getIdentifier());
				return true;
			}
		});
		return names;
	}
}
