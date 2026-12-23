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
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.function.BinaryOperator;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieProgramExecution;
import de.uni_freiburg.informatik.ultimate.boogie.BoogieTransformer;
import de.uni_freiburg.informatik.ultimate.boogie.DeclarationInformation;
import de.uni_freiburg.informatik.ultimate.boogie.DeclarationInformation.StorageClass;
import de.uni_freiburg.informatik.ultimate.boogie.ast.AssertStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.CallStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Expression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.FunctionApplication;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IdentifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.IfStatement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LeftHandSide;
import de.uni_freiburg.informatik.ultimate.boogie.ast.LoopInvariantSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.NamedAttribute;
import de.uni_freiburg.informatik.ultimate.boogie.ast.QuantifierExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Specification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.UnaryExpression;
import de.uni_freiburg.informatik.ultimate.boogie.ast.VariableLHS;
import de.uni_freiburg.informatik.ultimate.boogie.ast.WhileStatement;
import de.uni_freiburg.informatik.ultimate.boogie.output.BoogiePrettyPrinter;
import de.uni_freiburg.informatik.ultimate.core.lib.translation.DefaultTranslator;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelUtils;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.translation.AtomicTraceElement;
import de.uni_freiburg.informatik.ultimate.core.model.translation.AtomicTraceElement.AtomicTraceElementBuilder;
import de.uni_freiburg.informatik.ultimate.core.model.translation.AtomicTraceElement.StepInfo;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution.ProgramState;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.ProcedureInfo;

/**
 * Translates counterexamples on the Boogie program that strataToBoogie wrote back to the Strata program. It is the
 * first translator of the chain, i.e., the last one applied.
 *
 * <ul>
 * <li>Identifiers get their Strata names, from the identifier table of the source map: {@code x$v2} becomes
 * {@code x}, {@code a$2Eb} becomes {@code a.b}, {@code P$body} becomes {@code P}. The entry value {@code g$in} of an
 * {@code inout} parameter {@code g} becomes {@code old(g)}, which is what it stands for in Strata. A loop measure at
 * the start of an iteration ({@code $dec1}) is shown as {@code decreases}.</li>
 * <li>If two variables of a program state get the same Strata name (sibling blocks that declare the same name, or a
 * local named like a constant), each is shown as {@code name@L<line of its declaration>}.</li>
 * <li>Statements the exporter generated without a Strata counterpart ({@code g := g$in} at the start of a body, the
 * copy of a loop measure) are left out. A step that calls, returns or fails is never left out.</li>
 * </ul>
 * Locations need no translation: the Strata Core parser has already given each node its Strata location.
 *
 * If the translation fails, the untranslated counterexample is kept, so that a result is never lost.
 */
public class StrataBacktranslator
		extends DefaultTranslator<BoogieASTNode, BoogieASTNode, Expression, Expression, String, String, ILocation> {

	private static final String LINE_SEPARATOR = "@L";
	private static final String LABEL_ATTRIBUTE = "label";

	private final ILogger mLogger;
	private final Map<String, ProcedureInfo> mProcedures;
	private final Map<String, NameInfo> mGlobals;
	private final Set<Statement> mGenerated;
	private final Renamer mRenamer;

	/**
	 * @param procedures
	 *            the procedures of the source map, by Boogie name
	 * @param globals
	 *            the constants and functions of the source map, by Boogie name
	 * @param generated
	 *            the statements that the exporter generated without a Strata counterpart, by identity
	 */
	public StrataBacktranslator(final ILogger logger, final Map<String, ProcedureInfo> procedures,
			final Map<String, NameInfo> globals, final Set<Statement> generated) {
		super(BoogieASTNode.class, BoogieASTNode.class, Expression.class, Expression.class);
		mLogger = logger;
		mProcedures = procedures;
		mGlobals = globals;
		mGenerated = generated;
		mRenamer = new Renamer();
	}

	@Override
	public IProgramExecution<BoogieASTNode, Expression>
			translateProgramExecution(final IProgramExecution<BoogieASTNode, Expression> programExecution) {
		try {
			return translate(programExecution);
		} catch (final RuntimeException e) {
			mLogger.error("Could not translate the counterexample to Strata names, showing it with Boogie names", e);
			return programExecution;
		}
	}

	@Override
	public Expression translateExpression(final Expression expression) {
		if (expression == null) {
			return null;
		}
		try {
			return mRenamer.processExpression(expression);
		} catch (final RuntimeException e) {
			mLogger.error("Could not translate " + BoogiePrettyPrinter.print(expression) + " to Strata names", e);
			return expression;
		}
	}

	@Override
	public ProgramState<Expression> translateProgramState(final ProgramState<Expression> programState) {
		try {
			return translateState(programState);
		} catch (final RuntimeException e) {
			mLogger.error("Could not translate a program state to Strata names", e);
			return programState;
		}
	}

	@Override
	public String targetExpressionToString(final Expression expression) {
		return BoogiePrettyPrinter.print(expression);
	}

	@Override
	public List<String> targetTraceToString(final List<BoogieASTNode> trace) {
		final List<String> rtr = new ArrayList<>();
		for (final BoogieASTNode node : trace) {
			if (node instanceof final Statement stmt) {
				rtr.add(BoogiePrettyPrinter.print(stmt));
			} else {
				return super.targetTraceToString(trace);
			}
		}
		return rtr;
	}

	private IProgramExecution<BoogieASTNode, Expression>
			translate(final IProgramExecution<BoogieASTNode, Expression> pe) {
		final List<AtomicTraceElement<BoogieASTNode>> trace = new ArrayList<>();
		final Map<Integer, ProgramState<Expression>> states = new HashMap<>();
		states.put(-1, translateState(pe.getInitialProgramState()));
		final int length = pe.getLength();
		for (int i = 0; i < length; i++) {
			final AtomicTraceElement<BoogieASTNode> ate = pe.getTraceElement(i);
			if (i < length - 1 && isHidden(ate)) {
				continue;
			}
			final BoogieASTNode elem = ate.getTraceElement();
			final BoogieASTNode step = ate.getStep();
			final BoogieASTNode newStep = rename(step);
			final BoogieASTNode newElem;
			if (elem == step) {
				newElem = newStep;
			} else if (elem instanceof IfStatement || elem instanceof WhileStatement) {
				// only the condition (the step) is shown
				newElem = elem;
			} else {
				newElem = rename(elem);
			}
			trace.add(AtomicTraceElementBuilder.from(ate).setElement(newElem).setStep(newStep)
					.setProcedures(procedureName(ate.getPrecedingProcedure()),
							procedureName(ate.getSucceedingProcedure()))
					.build());
			states.put(trace.size() - 1, translateState(pe.getProgramState(i)));
		}
		return new BoogieProgramExecution(states, trace, pe.isConcurrent());
	}

	private boolean isHidden(final AtomicTraceElement<BoogieASTNode> ate) {
		return ate.hasStepInfo(StepInfo.NONE) && ate.getTraceElement() instanceof Statement
				&& mGenerated.contains(ate.getTraceElement()) && ate.getStep() == ate.getTraceElement();
	}

	private BoogieASTNode rename(final BoogieASTNode node) {
		if (node instanceof final Statement stmt) {
			return mRenamer.processStatement(stmt);
		}
		if (node instanceof final Expression expr) {
			return mRenamer.processExpression(expr);
		}
		if (node instanceof final LoopInvariantSpecification inv) {
			final Expression formula = mRenamer.processExpression(inv.getFormula());
			if (formula == inv.getFormula()) {
				return inv;
			}
			final LoopInvariantSpecification rtr =
					new LoopInvariantSpecification(inv.getLocation(), inv.isFree(), formula);
			ModelUtils.copyAnnotations(inv, rtr);
			return rtr;
		}
		if (node instanceof final Specification spec) {
			return mRenamer.processSpecification(spec);
		}
		return node;
	}

	/**
	 * The variables of a program state with their Strata names. Variables with the same Strata name are told apart by
	 * the line of their declaration, else by their Boogie name.
	 */
	private ProgramState<Expression> translateState(final ProgramState<Expression> state) {
		if (state == null) {
			return null;
		}
		final Map<Expression, Expression> newVars = new LinkedHashMap<>();
		for (final Expression var : state.getVariables()) {
			newVars.put(var, mRenamer.processExpression(var));
		}
		disambiguate(newVars, this::withDeclarationLine);
		disambiguate(newVars, (oldVar, newVar) -> oldVar);
		final Map<Expression, Collection<Expression>> rtr = new LinkedHashMap<>();
		for (final Entry<Expression, Expression> entry : newVars.entrySet()) {
			final Collection<Expression> values = new ArrayList<>();
			for (final Expression value : state.getValues(entry.getKey())) {
				values.add(mRenamer.processExpression(value));
			}
			rtr.put(entry.getValue(), values);
		}
		return new ProgramState<>(rtr, Expression.class);
	}

	/**
	 * Replaces each new variable whose printed form is shared with another one by {@code alternative}.
	 */
	private static void disambiguate(final Map<Expression, Expression> newVars,
			final BinaryOperator<Expression> alternative) {
		final Map<String, Integer> count = new HashMap<>();
		for (final Expression newVar : newVars.values()) {
			count.merge(BoogiePrettyPrinter.print(newVar), 1, Integer::sum);
		}
		final Set<String> shared = new HashSet<>();
		for (final Entry<String, Integer> entry : count.entrySet()) {
			if (entry.getValue() > 1) {
				shared.add(entry.getKey());
			}
		}
		if (shared.isEmpty()) {
			return;
		}
		for (final Entry<Expression, Expression> entry : newVars.entrySet()) {
			if (shared.contains(BoogiePrettyPrinter.print(entry.getValue()))) {
				entry.setValue(alternative.apply(entry.getKey(), entry.getValue()));
			}
		}
	}

	private Expression withDeclarationLine(final Expression oldVar, final Expression newVar) {
		if (!(oldVar instanceof final IdentifierExpression id)) {
			return newVar;
		}
		final NameInfo info = lookup(id.getIdentifier(), id.getDeclarationInformation());
		if (info == null || info.line() < 0) {
			return newVar;
		}
		final IdentifierExpression named = new IdentifierExpression(id.getLocation(), id.getType(),
				info.name() + LINE_SEPARATOR + info.line(), id.getDeclarationInformation());
		if (NameInfo.KIND_INOUT_ENTRY.equals(info.kind())) {
			return new UnaryExpression(id.getLocation(), id.getType(), UnaryExpression.Operator.OLD, named);
		}
		return named;
	}

	/**
	 * @return the entry of the identifier table for a Boogie variable or constant, or null
	 */
	private NameInfo lookup(final String boogieName, final DeclarationInformation declInfo) {
		if (declInfo != null) {
			final StorageClass storage = declInfo.getStorageClass();
			if (storage == StorageClass.QUANTIFIED) {
				return null;
			}
			if (storage == StorageClass.GLOBAL) {
				return mGlobals.get(boogieName);
			}
			final ProcedureInfo proc = declInfo.getProcedure() == null ? null : mProcedures.get(declInfo.getProcedure());
			if (proc != null) {
				return proc.variables().get(boogieName);
			}
		}
		return mGlobals.get(boogieName);
	}

	private String procedureName(final String boogieName) {
		if (boogieName == null) {
			return null;
		}
		final ProcedureInfo proc = mProcedures.get(boogieName);
		return proc != null ? proc.info().name() : StrataNames.decode(boogieName);
	}

	private String functionName(final String boogieName) {
		final NameInfo info = mGlobals.get(boogieName);
		return info != null ? info.name() : StrataNames.decode(boogieName);
	}

	/**
	 * Renames identifiers, functions and called procedures to their Strata names. Unchanged subtrees are shared.
	 */
	private final class Renamer extends BoogieTransformer {

		/** How many quantifiers enclose the expression being processed. */
		private int mQuantifierDepth;

		@Override
		protected Expression processExpression(final Expression expr) {
			if (expr instanceof final IdentifierExpression id) {
				return renameIdentifier(id);
			}
			if (expr instanceof QuantifierExpression) {
				mQuantifierDepth++;
				final Expression rtr;
				try {
					rtr = super.processExpression(expr);
				} finally {
					mQuantifierDepth--;
				}
				// bound variables by their Strata names, once the free identifiers of the quantifier have theirs
				return mQuantifierDepth == 0 && rtr instanceof final QuantifierExpression quant
						? StrataBoundNames.restore(quant)
						: rtr;
			}
			if (expr instanceof final FunctionApplication app) {
				final Expression[] args = processExpressions(app.getArguments());
				final String name = functionName(app.getIdentifier());
				if (args == app.getArguments() && name.equals(app.getIdentifier())) {
					return app;
				}
				final FunctionApplication rtr = new FunctionApplication(app.getLocation(), app.getType(), name, args);
				ModelUtils.copyAnnotations(app, rtr);
				return rtr;
			}
			return super.processExpression(expr);
		}

		@Override
		protected Statement processStatement(final Statement statement) {
			final Statement rtr = super.processStatement(statement);
			// An assertion that Ultimate generates (e.g., for a loop cut or an ensures clause) may have no attributes
			// at all (null); the Boogie AST allows that.
			if (rtr instanceof final AssertStatement assertStmt && assertStmt.getAttributes() != null
					&& assertStmt.getAttributes().length > 0) {
				// The label is the name of the obligation, which the result message names already.
				final NamedAttribute[] attributes = Arrays.stream(assertStmt.getAttributes())
						.filter(a -> !LABEL_ATTRIBUTE.equals(a.getName())).toArray(NamedAttribute[]::new);
				if (attributes.length < assertStmt.getAttributes().length) {
					final AssertStatement unlabelled =
							new AssertStatement(assertStmt.getLocation(), attributes, assertStmt.getFormula());
					ModelUtils.copyAnnotations(statement, unlabelled);
					return unlabelled;
				}
			}
			if (rtr instanceof final CallStatement call) {
				final String name = procedureName(call.getMethodName());
				if (!name.equals(call.getMethodName())) {
					final CallStatement renamed = new CallStatement(call.getLocation(), call.getAttributes(),
							call.isForall(), call.getLhs(), name, call.getArguments());
					ModelUtils.copyAnnotations(statement, renamed);
					return renamed;
				}
			}
			return rtr;
		}

		/**
		 * Overridden only to make it visible to the enclosing class.
		 */
		@Override
		protected Specification processSpecification(final Specification spec) {
			return super.processSpecification(spec);
		}

		@Override
		protected LeftHandSide processLeftHandSide(final LeftHandSide lhs) {
			if (lhs instanceof final VariableLHS var) {
				final String name = variableName(var.getIdentifier(), var.getDeclarationInformation());
				if (name == null || name.equals(var.getIdentifier())) {
					return var;
				}
				final VariableLHS rtr =
						new VariableLHS(var.getLocation(), var.getType(), name, var.getDeclarationInformation());
				ModelUtils.copyAnnotations(var, rtr);
				return rtr;
			}
			return super.processLeftHandSide(lhs);
		}

		private Expression renameIdentifier(final IdentifierExpression id) {
			final DeclarationInformation declInfo = id.getDeclarationInformation();
			if (declInfo != null && declInfo.getStorageClass() == StorageClass.QUANTIFIED) {
				return id;
			}
			final NameInfo info = lookup(id.getIdentifier(), declInfo);
			final String name = info != null ? info.name() : StrataNames.decode(id.getIdentifier());
			final boolean isEntry = info != null ? NameInfo.KIND_INOUT_ENTRY.equals(info.kind())
					: StrataNames.isInoutEntry(id.getIdentifier());
			if (!isEntry && name.equals(id.getIdentifier())) {
				return id;
			}
			final IdentifierExpression renamed =
					new IdentifierExpression(id.getLocation(), id.getType(), name, declInfo);
			ModelUtils.copyAnnotations(id, renamed);
			if (isEntry) {
				return new UnaryExpression(id.getLocation(), id.getType(), UnaryExpression.Operator.OLD, renamed);
			}
			return renamed;
		}

		/**
		 * @return the Strata name of a variable on the left-hand side of an assignment, a {@code havoc} or a call
		 */
		private String variableName(final String boogieName, final DeclarationInformation declInfo) {
			if (declInfo != null && declInfo.getStorageClass() == StorageClass.QUANTIFIED) {
				return null;
			}
			final NameInfo info = lookup(boogieName, declInfo);
			return info != null ? info.name() : StrataNames.decode(boogieName);
		}
	}
}
