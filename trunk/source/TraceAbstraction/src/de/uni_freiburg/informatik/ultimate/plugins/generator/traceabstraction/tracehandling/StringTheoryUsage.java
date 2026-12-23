/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling;

import java.util.Collections;
import java.util.EnumSet;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Optional;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.automata.Word;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.ICallAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IInternalAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IReturnAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.DeclarableDatatypes;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.DeclarableFunctionSymbol;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.DeclarableSortSymbol;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.ISmtDeclarable;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.StringSorts;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.SolverMode;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer.RefinementStrategy;

/**
 * Finds uses of the SMT-LIB theory of strings (the sorts {@code String} and {@code RegLan}) in what a trace check sends
 * to its solver, and rejects refinement strategies whose solvers do not support that theory.
 * <p>
 * A trace check replays the whole declaration history of the ICFG's script into its solver (see
 * {@code SmtFunctionsAndAxioms#transferAllSymbols}), then asserts the axioms and the formulas of the trace. So a use is
 * a declared or defined symbol, a sort definition, or a term of the axioms or the trace whose sort, or the sort of a
 * function symbol or bound variable in it, contains {@code String} or {@code RegLan}, also as argument of a sort such
 * as an array, or in a field of a datatype (see {@link StringSorts}).
 * <p>
 * SMTInterpol, MathSAT and Bitwuzla have no strings. Of the refinement strategies, {@link RefinementStrategy#SPIDER}
 * uses only cvc5 and z3; {@link RefinementStrategy#FIXED_PREFERENCES} uses the solver of the settings, which is
 * rejected only if it is SMTInterpol or MathSAT in interpolation mode. Any other strategy is rejected, with a message
 * that names the first use found.
 */
public final class StringTheoryUsage {

	private static final int MAX_TERM_LENGTH_IN_MESSAGE = 200;

	/**
	 * Solver modes of {@link RefinementStrategy#FIXED_PREFERENCES} whose solver has no strings.
	 */
	private static final Set<SolverMode> SOLVER_MODES_WITHOUT_STRINGS = EnumSet.of(SolverMode.Internal_SMTInterpol,
			SolverMode.External_SMTInterpolInterpolationMode, SolverMode.External_MathsatInterpolationMode);

	private final CfgSmtToolkit mCsToolkit;
	private final Set<ISmtDeclarable> mCheckedDeclarations = Collections.newSetFromMap(new IdentityHashMap<>());
	private final Set<Term> mCheckedFormulas = new HashSet<>();
	private String mUseInDeclarations;

	public StringTheoryUsage(final CfgSmtToolkit csToolkit) {
		mCsToolkit = csToolkit;
	}

	/**
	 * Whether a refinement strategy uses only solvers that support the theory of strings.
	 *
	 * @param strategy
	 *            the refinement strategy
	 * @param separateSolver
	 *            whether trace checks use their own solver instead of the ICFG's (for
	 *            {@link RefinementStrategy#FIXED_PREFERENCES})
	 * @param solverMode
	 *            the solver mode of the settings (for {@link RefinementStrategy#FIXED_PREFERENCES})
	 */
	public static boolean supportsStrings(final RefinementStrategy strategy, final boolean separateSolver,
			final SolverMode solverMode) {
		switch (strategy) {
		case SPIDER:
			return true;
		case FIXED_PREFERENCES:
			return !separateSolver || !SOLVER_MODES_WITHOUT_STRINGS.contains(solverMode);
		default:
			return false;
		}
	}

	/**
	 * Throws if the refinement strategy does not support the theory of strings and a trace check of the trace would
	 * use it.
	 *
	 * @throws UnsupportedOperationException
	 *             naming the strategy and the first use found
	 */
	public synchronized void checkRefinementStrategy(final RefinementStrategy strategy, final boolean separateSolver,
			final SolverMode solverMode, final Word<? extends IAction> trace) {
		if (supportsStrings(strategy, separateSolver, solverMode)) {
			return;
		}
		final Optional<String> use = findUse(trace);
		if (use.isPresent()) {
			throw new UnsupportedOperationException(String.format(
					"Refinement strategy %s does not support the SMT theory of strings, which this trace check needs: "
							+ "%s. Use refinement strategy %s.",
					strategy, use.get(), RefinementStrategy.SPIDER));
		}
	}

	/**
	 * @return a description of the first use of the theory of strings in what a trace check of the trace sends to its
	 *         solver, if there is one
	 */
	public synchronized Optional<String> findUse(final Word<? extends IAction> trace) {
		if (mUseInDeclarations == null) {
			mUseInDeclarations = findUseInDeclarations().orElse(null);
		}
		if (mUseInDeclarations != null) {
			return Optional.of(mUseInDeclarations);
		}
		final Optional<String> inAxioms =
				findUseInFormula(mCsToolkit.getSmtFunctionsAndAxioms().getAxioms().getFormula(), "the axioms");
		if (inAxioms.isPresent()) {
			return inAxioms;
		}
		for (final IAction action : trace) {
			final Term formula;
			if (action instanceof IInternalAction) {
				formula = ((IInternalAction) action).getTransformula().getFormula();
			} else if (action instanceof ICallAction) {
				formula = ((ICallAction) action).getLocalVarsAssignment().getFormula();
			} else if (action instanceof IReturnAction) {
				formula = ((IReturnAction) action).getAssignmentOfReturn().getFormula();
			} else {
				throw new UnsupportedOperationException("Unknown kind of action: " + action.getClass());
			}
			final Optional<String> inAction = findUseInFormula(formula, "the trace");
			if (inAction.isPresent()) {
				return inAction;
			}
		}
		return Optional.empty();
	}

	private Optional<String> findUseInDeclarations() {
		final HistoryRecordingScript history =
				HistoryRecordingScript.extractHistoryRecordingScript(mCsToolkit.getManagedScript().getScript());
		if (history == null) {
			throw new IllegalStateException("The script of the ICFG records no declaration history");
		}
		for (final ISmtDeclarable declarable : history.getSymbolTable().values()) {
			if (!mCheckedDeclarations.add(declarable)) {
				continue;
			}
			final Optional<String> use = findUseInDeclaration(declarable);
			if (use.isPresent()) {
				return use;
			}
		}
		return Optional.empty();
	}

	private static Optional<String> findUseInDeclaration(final ISmtDeclarable declarable) {
		if (declarable instanceof DeclarableFunctionSymbol) {
			final DeclarableFunctionSymbol fun = (DeclarableFunctionSymbol) declarable;
			for (final Sort sort : fun.getParamSorts()) {
				if (StringSorts.containsStringSort(sort)) {
					return Optional.of(String.format("symbol %s has a parameter of sort %s", fun.getName(), sort));
				}
			}
			if (StringSorts.containsStringSort(fun.getResultSort())) {
				return Optional.of(String.format("symbol %s has sort %s", fun.getName(), fun.getResultSort()));
			}
			if (fun.getDefinition() != null) {
				return findUseInTerm(fun.getDefinition(), "the definition of " + fun.getName());
			}
			return Optional.empty();
		}
		if (declarable instanceof DeclarableSortSymbol) {
			final DeclarableSortSymbol sortSymbol = (DeclarableSortSymbol) declarable;
			if (sortSymbol.getDefinition() != null && StringSorts.containsStringSort(sortSymbol.getDefinition())) {
				return Optional.of(String.format("sort %s is defined as %s", sortSymbol.getName(),
						sortSymbol.getDefinition()));
			}
			return Optional.empty();
		}
		if (declarable instanceof DeclarableDatatypes) {
			// containsStringSort follows the fields of the constructors, also into other datatypes
			for (final Sort datatype : ((DeclarableDatatypes) declarable).getSorts()) {
				if (StringSorts.containsStringSort(datatype)) {
					return Optional.of(String.format("datatype %s has a field whose sort contains String or RegLan",
							datatype));
				}
			}
			return Optional.empty();
		}
		throw new UnsupportedOperationException("Unknown kind of declaration: " + declarable.getClass());
	}

	private Optional<String> findUseInFormula(final Term formula, final String where) {
		if (mCheckedFormulas.contains(formula)) {
			return Optional.empty();
		}
		final Optional<String> use = findUseInTerm(formula, where);
		if (use.isEmpty()) {
			mCheckedFormulas.add(formula);
		}
		return use;
	}

	private static Optional<String> findUseInTerm(final Term term, final String where) {
		return StringSorts.findUse(term).map(use -> describe(where, use.term(), use.sort()));
	}

	private static String describe(final String where, final Term term, final Sort sort) {
		String text = term.toString();
		if (text.length() > MAX_TERM_LENGTH_IN_MESSAGE) {
			text = text.substring(0, MAX_TERM_LENGTH_IN_MESSAGE) + "...";
		}
		return String.format("%s contains %s, which uses sort %s", where, text, sort);
	}
}
