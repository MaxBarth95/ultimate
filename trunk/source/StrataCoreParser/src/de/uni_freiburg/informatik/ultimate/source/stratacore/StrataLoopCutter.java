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
import java.util.Collections;
import java.util.EnumSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieAstCopier;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ArrayLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssertStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssignmentStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssumeStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AtomicStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Body;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BooleanLiteral;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BreakStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.CallStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.GotoStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.HavocStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Label;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LeftHandSide;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ModifiesSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedAttribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Procedure;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ReturnStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Specification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.StructLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VarList;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableDeclaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.boogie.type.BoogieType;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.CheckMessageProvider;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Overapprox;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;

/**
 * Cuts every loop that has a checked invariant at its invariants, as Boogie and {@code strata verify} do
 * (docs/strata-frontend/LOOP-INVARIANTS.md). Optional: preference
 * {@link StrataCorePreferenceInitializer#LABEL_CUT_LOOPS}.
 *
 * <pre>
 * while (g) invariant I; { B }
 * </pre>
 *
 * becomes
 *
 * <pre>
 * assert I;                                     // the invariant on entry
 * if (g) {                                      // else: the loop ends at once, the state is unchanged
 *   havoc M;                                    // Overapprox: a counterexample through it is reported as unknown
 *   assume I;
 *   while (g) { B; assert I; assume false; }    // one iteration from an arbitrary state that satisfies I
 * }
 * </pre>
 *
 * where {@code M} are the variables that {@code B} may modify. Every checked invariant is asserted on entry and after
 * the body, every invariant (checked or free) is assumed after the havoc, a free invariant also on entry. The new loop
 * keeps {@code break} and jumps out of the loop meaningful. As in Strata's loop elimination, a loop that is not entered
 * keeps its state (the {@code if}); after one or more iterations the state is arbitrary apart from the invariants and
 * the negated guard.
 *
 * <p>
 * If all assertions of the result hold, so do those of the original program: the invariants are then inductive, hold
 * at every visit of the loop head, and once the loop is entered, the havoc covers every state the original program can
 * have there. A counterexample through the havoc may not be one of the original program (the invariant may be too
 * weak); the havoc carries an {@link Overapprox} annotation, so that Ultimate reports such a counterexample as unknown.
 * A counterexample that passes no havoc is one of the original program: the code before each cut loop is unchanged,
 * the assertion on entry is the check of the first visit of the loop head, and a loop that is not entered is left with
 * the state unchanged, as in the original program.
 *
 * <p>
 * Programs on which the construction would not be sound are rejected with a {@link StrataExporterException}: a jump
 * from outside a cut loop into its body, a labelled {@code break} to a statement outside the body, a modified global
 * shadowed by a local variable, and statements that the exporter never writes (fork, join).
 */
public final class StrataLoopCutter {

	/** The reason of the overapproximation, shown when a counterexample passes the havoc of a cut. */
	public static final String OVERAPPROXIMATION = "the loop cut at its invariants";

	/** As the Boogie parser writes them: an empty array, not null (the backtranslation relies on it). */
	private static final NamedAttribute[] NO_ATTRIBUTES = new NamedAttribute[0];

	private static final String ON_ENTRY = " on entry to the loop";
	private static final String AFTER_ITERATION = " after an iteration of the loop that starts in an arbitrary "
			+ "state satisfying its invariants (loop cut at its invariants)";

	/** For each procedure, the global variables it may modify (its modifies clauses). */
	private final Map<String, Set<String>> mModifies;

	/** Names of the parameters and local variables of the current procedure. */
	private Set<String> mLocals;
	/** All goto statements of the current procedure (by identity). */
	private Set<GotoStatement> mGotos;
	private String mProcedure;

	private StrataLoopCutter(final Map<String, Set<String>> modifies) {
		mModifies = modifies;
	}

	/**
	 * @return {@code unit} with every loop that has a checked invariant cut at its invariants; {@code unit} itself if
	 *         there is no such loop
	 * @throws StrataExporterException
	 *             if a loop cannot be cut soundly
	 */
	public static Unit cut(final Unit unit) {
		final Map<String, Set<String>> modifies = new HashMap<>();
		for (final Declaration d : unit.getDeclarations()) {
			if (d instanceof final Procedure p && p.getSpecification() != null) {
				final Set<String> globals = new LinkedHashSet<>();
				for (final Specification spec : p.getSpecification()) {
					if (spec instanceof final ModifiesSpecification mod) {
						for (final VariableLHS var : mod.getIdentifiers()) {
							globals.add(var.getIdentifier());
						}
					}
				}
				modifies.put(p.getIdentifier(), globals);
			}
		}
		final StrataLoopCutter cutter = new StrataLoopCutter(modifies);
		final Declaration[] decls = unit.getDeclarations();
		final Declaration[] newDecls = new Declaration[decls.length];
		boolean changed = false;
		for (int i = 0; i < decls.length; i++) {
			newDecls[i] = decls[i] instanceof final Procedure p ? cutter.cutProcedure(p) : decls[i];
			changed |= newDecls[i] != decls[i];
		}
		if (!changed) {
			return unit;
		}
		final Unit result = new Unit(unit.getLocation(), newDecls);
		ModelUtils.copyAnnotations(unit, result);
		return result;
	}

	private Procedure cutProcedure(final Procedure proc) {
		final Body body = proc.getBody();
		if (body == null) {
			return proc;
		}
		mProcedure = proc.getIdentifier();
		mLocals = new HashSet<>();
		addNames(proc.getInParams(), mLocals);
		addNames(proc.getOutParams(), mLocals);
		for (final VariableDeclaration decl : body.getLocalVars()) {
			addNames(decl.getVariables(), mLocals);
		}
		mGotos = Collections.newSetFromMap(new IdentityHashMap<>());
		collectGotos(body.getBlock(), mGotos);
		final Statement[] block = cutBlock(body.getBlock());
		if (block == body.getBlock()) {
			return proc;
		}
		final Body newBody = new Body(body.getLocation(), body.getLocalVars(), block);
		ModelUtils.copyAnnotations(body, newBody);
		final Procedure result = new Procedure(proc.getLocation(), proc.getAttributes(), proc.getIdentifier(),
				proc.getTypeParams(), proc.getInParams(), proc.getOutParams(), proc.getSpecification(), newBody);
		ModelUtils.copyAnnotations(proc, result);
		return result;
	}

	private static void addNames(final VarList[] varLists, final Set<String> names) {
		if (varLists == null) {
			return;
		}
		for (final VarList vl : varLists) {
			names.addAll(Arrays.asList(vl.getIdentifiers()));
		}
	}

	/**
	 * @return the block with its loops cut, the same array if nothing changed
	 */
	private Statement[] cutBlock(final Statement[] block) {
		final List<Statement> result = new ArrayList<>(block.length);
		boolean changed = false;
		for (final Statement st : block) {
			if (st instanceof final WhileStatement loop) {
				final Statement[] body = cutBlock(loop.getBody());
				if (hasCheckedInvariant(loop)) {
					result.addAll(cutLoop(loop, body));
					changed = true;
				} else if (body != loop.getBody()) {
					final WhileStatement newLoop =
							new WhileStatement(loop.getLocation(), loop.getCondition(), loop.getInvariants(), body);
					ModelUtils.copyAnnotations(loop, newLoop);
					result.add(newLoop);
					changed = true;
				} else {
					result.add(st);
				}
			} else if (st instanceof final IfStatement ite) {
				final Statement[] thenPart = cutBlock(ite.getThenPart());
				final Statement[] elsePart = cutBlock(ite.getElsePart());
				if (thenPart != ite.getThenPart() || elsePart != ite.getElsePart()) {
					final IfStatement newIte =
							new IfStatement(ite.getLocation(), ite.getCondition(), thenPart, elsePart);
					ModelUtils.copyAnnotations(ite, newIte);
					result.add(newIte);
					changed = true;
				} else {
					result.add(st);
				}
			} else if (st instanceof final AtomicStatement atomic) {
				if (containsLoopWithInvariant(atomic.getBody())) {
					throw new StrataExporterException("Cannot cut the loops of procedure " + mProcedure
							+ " at their invariants: a loop with invariants inside an atomic statement, which the "
							+ "Strata to Boogie exporter never writes");
				}
				result.add(st);
			} else {
				result.add(st);
			}
		}
		return changed ? result.toArray(new Statement[result.size()]) : block;
	}

	private static boolean hasCheckedInvariant(final WhileStatement loop) {
		return Arrays.stream(loop.getInvariants()).anyMatch(inv -> !inv.isFree());
	}

	private static boolean containsLoopWithInvariant(final Statement[] block) {
		for (final Statement st : block) {
			if (st instanceof final WhileStatement loop
					&& (loop.getInvariants().length > 0 || containsLoopWithInvariant(loop.getBody()))
					|| st instanceof final IfStatement ite && (containsLoopWithInvariant(ite.getThenPart())
							|| containsLoopWithInvariant(ite.getElsePart()))
					|| st instanceof final AtomicStatement atomic && containsLoopWithInvariant(atomic.getBody())) {
				return true;
			}
		}
		return false;
	}

	/**
	 * @param body
	 *            the body of {@code loop}, with its inner loops already cut
	 */
	private List<Statement> cutLoop(final WhileStatement loop, final Statement[] body) {
		final ILocation loc = loop.getLocation();
		checkJumps(loop, body);
		final Set<String> modified = new LinkedHashSet<>();
		collectModified(body, modified);

		final List<Statement> result = new ArrayList<>();
		final LoopInvariantSpecification[] invariants = loop.getInvariants();
		// The first visit of the loop head, as Ultimate executes it: checked invariants asserted, free ones assumed.
		for (final LoopInvariantSpecification inv : invariants) {
			result.add(inv.isFree() ? new AssumeStatement(inv.getLocation(), NO_ATTRIBUTES, copy(inv.getFormula()))
					: check(inv, ON_ENTRY));
		}
		final List<Statement> entered = new ArrayList<>();
		final Statement havoc;
		if (modified.isEmpty()) {
			// Nothing to havoc; the marker keeps a counterexample through the cut unknown all the same.
			havoc = new AssumeStatement(loc, NO_ATTRIBUTES, new BooleanLiteral(loc, BoogieType.TYPE_BOOL, true));
		} else {
			havoc = new HavocStatement(loc,
					modified.stream().map(v -> new VariableLHS(loc, v)).toArray(VariableLHS[]::new));
		}
		new Overapprox(OVERAPPROXIMATION, loc).annotate(havoc);
		entered.add(havoc);
		for (final LoopInvariantSpecification inv : invariants) {
			entered.add(new AssumeStatement(inv.getLocation(), NO_ATTRIBUTES, copy(inv.getFormula())));
		}

		final List<Statement> newBody = new ArrayList<>(Arrays.asList(body));
		for (final LoopInvariantSpecification inv : invariants) {
			if (!inv.isFree()) {
				newBody.add(check(inv, AFTER_ITERATION));
			}
		}
		newBody.add(new AssumeStatement(loc, NO_ATTRIBUTES, new BooleanLiteral(loc, BoogieType.TYPE_BOOL, false)));
		final WhileStatement newLoop = new WhileStatement(loc, loop.getCondition(), new LoopInvariantSpecification[0],
				newBody.toArray(new Statement[newBody.size()]));
		ModelUtils.copyAnnotations(loop, newLoop);
		entered.add(newLoop);
		// The guard in the state before the loop: if it fails, the loop ends with the state unchanged.
		result.add(new IfStatement(loc, copy(loop.getCondition()), entered.toArray(new Statement[entered.size()]),
				new Statement[0]));
		return result;
	}

	/**
	 * The check of a loop invariant as an assertion at the location of the invariant, with the specification kind and
	 * the messages of the invariant's check, extended by {@code where}.
	 */
	private static AssertStatement check(final LoopInvariantSpecification inv, final String where) {
		final AssertStatement result = new AssertStatement(inv.getLocation(), NO_ATTRIBUTES, copy(inv.getFormula()));
		final Check old = Check.getAnnotation(inv);
		final Set<Spec> specs = old == null ? EnumSet.of(Spec.INVARIANT) : EnumSet.copyOf(old.getSpec());
		final String positive = old == null ? "loop invariant always holds" : old.getPositiveMessage();
		final String negative = old == null ? "loop invariant can be violated" : old.getNegativeMessage();
		final CheckMessageProvider messages = new CheckMessageProvider();
		for (final Spec spec : specs) {
			messages.registerPositiveMessageOverride(spec, () -> positive + where);
			messages.registerNegativeMessageOverride(spec, () -> negative + where);
		}
		new Check(specs, messages).annotate(result);
		return result;
	}

	private static Expression copy(final Expression expr) {
		return new ExpressionCopier().copyExpression(expr);
	}

	/**
	 * Rejects jumps that would bypass the havoc of the cut: a goto from outside the body to a label inside it, and a
	 * labelled break inside the body to a statement outside it.
	 */
	private void checkJumps(final WhileStatement loop, final Statement[] body) {
		final Set<String> labels = new HashSet<>();
		collectLabels(body, labels);
		final Set<GotoStatement> inside = Collections.newSetFromMap(new IdentityHashMap<>());
		collectGotos(body, inside);
		for (final GotoStatement jump : mGotos) {
			if (inside.contains(jump)) {
				continue;
			}
			for (final String target : jump.getLabels()) {
				if (labels.contains(target)) {
					throw new StrataExporterException("Cannot cut the loop at " + loop.getLocation() + " of procedure "
							+ mProcedure + " at its invariants: the goto at " + jump.getLocation()
							+ " jumps from outside the loop to its label " + target);
				}
			}
		}
		checkBreaks(loop, body, labels);
	}

	private void checkBreaks(final WhileStatement loop, final Statement[] block, final Set<String> labels) {
		for (final Statement st : block) {
			if (st instanceof final BreakStatement br && br.getLabel() != null && !labels.contains(br.getLabel())) {
				throw new StrataExporterException("Cannot cut the loop at " + loop.getLocation() + " of procedure "
						+ mProcedure + " at its invariants: the break at " + br.getLocation()
						+ " leaves the statement labelled " + br.getLabel() + " outside the loop");
			}
			for (final Statement[] sub : subBlocks(st)) {
				checkBreaks(loop, sub, labels);
			}
		}
	}

	private static void collectLabels(final Statement[] block, final Set<String> labels) {
		for (final Statement st : block) {
			if (st instanceof final Label label) {
				labels.add(label.getName());
			}
			for (final Statement[] sub : subBlocks(st)) {
				collectLabels(sub, labels);
			}
		}
	}

	private static void collectGotos(final Statement[] block, final Set<GotoStatement> gotos) {
		for (final Statement st : block) {
			if (st instanceof final GotoStatement jump) {
				gotos.add(jump);
			}
			for (final Statement[] sub : subBlocks(st)) {
				collectGotos(sub, gotos);
			}
		}
	}

	private static List<Statement[]> subBlocks(final Statement st) {
		if (st instanceof final IfStatement ite) {
			return List.<Statement[]> of(ite.getThenPart(), ite.getElsePart());
		}
		if (st instanceof final WhileStatement loop) {
			return List.<Statement[]> of(loop.getBody());
		}
		if (st instanceof final AtomicStatement atomic) {
			return List.<Statement[]> of(atomic.getBody());
		}
		return List.of();
	}

	/**
	 * Adds the variables that {@code block} may modify to {@code modified}: targets of assignments, havocs and calls,
	 * and the globals in the modifies clauses of called procedures (Ultimate's type checker ensures that a procedure
	 * modifies only those, also through its callees).
	 */
	private void collectModified(final Statement[] block, final Set<String> modified) {
		for (final Statement st : block) {
			if (st instanceof final AssignmentStatement assign) {
				for (final LeftHandSide lhs : assign.getLhs()) {
					modified.add(rootVariable(lhs));
				}
			} else if (st instanceof final HavocStatement havoc) {
				for (final VariableLHS var : havoc.getIdentifiers()) {
					modified.add(var.getIdentifier());
				}
			} else if (st instanceof final CallStatement call) {
				for (final VariableLHS var : call.getLhs()) {
					modified.add(var.getIdentifier());
				}
				final Set<String> globals = mModifies.get(call.getMethodName());
				if (globals == null) {
					throw new StrataExporterException("Cannot cut the loops of procedure " + mProcedure
							+ " at their invariants: no declaration of the called procedure " + call.getMethodName());
				}
				for (final String global : globals) {
					if (mLocals.contains(global)) {
						throw new StrataExporterException("Cannot cut the loops of procedure " + mProcedure
								+ " at their invariants: " + call.getMethodName() + " modifies the global variable "
								+ global + ", which a local variable of " + mProcedure + " shadows");
					}
					modified.add(global);
				}
			} else if (st instanceof AssertStatement || st instanceof AssumeStatement || st instanceof Label
					|| st instanceof GotoStatement || st instanceof BreakStatement || st instanceof ReturnStatement) {
				// modifies nothing
			} else if (st instanceof IfStatement || st instanceof WhileStatement || st instanceof AtomicStatement) {
				for (final Statement[] sub : subBlocks(st)) {
					collectModified(sub, modified);
				}
			} else {
				throw new StrataExporterException("Cannot cut the loops of procedure " + mProcedure
						+ " at their invariants: unexpected statement " + st.getClass().getSimpleName() + " at "
						+ st.getLocation() + " in a loop body");
			}
		}
	}

	private static String rootVariable(final LeftHandSide lhs) {
		if (lhs instanceof final VariableLHS var) {
			return var.getIdentifier();
		}
		if (lhs instanceof final ArrayLHS array) {
			return rootVariable(array.getArray());
		}
		if (lhs instanceof final StructLHS struct) {
			return rootVariable(struct.getStruct());
		}
		throw new StrataExporterException("Unexpected left-hand side " + lhs.getClass().getSimpleName() + " at "
				+ lhs.getLocation());
	}

	/** A deep copy of an expression, so that no AST node is shared between the statements of a cut. */
	private static final class ExpressionCopier extends BoogieAstCopier {
		Expression copyExpression(final Expression expr) {
			return processExpression(expr);
		}
	}
}
