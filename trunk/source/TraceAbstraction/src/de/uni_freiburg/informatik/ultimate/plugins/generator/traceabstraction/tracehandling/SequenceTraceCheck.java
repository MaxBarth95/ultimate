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

import java.io.IOException;
import java.util.Collections;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.DeclarableSortSymbol;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.ISmtDeclarable;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.TraceCheckReasonUnknown;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.TraceCheckReasonUnknown.ExceptionHandlingCategory;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.ExternalSolver;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.DefaultTransFormulas;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheck;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.SequenceScriptor;

/**
 * Trace check that looks for an execution in which the axiomatized sequences of Strata are the sequences of Z3 (see
 * {@link SequenceScriptor}). It either finds one, then the trace is feasible, or it is undecided; it never says that a
 * trace is infeasible.
 * <p>
 * Z3 runs without model-based quantifier instantiation. If a quantified axiom is left that Z3 cannot prove for its
 * sequences, the check hence ends soon instead of searching for a model without end.
 *
 * @param <L>
 *            The type of transitions in the trace
 */
public final class SequenceTraceCheck<L extends IIcfgTransition<?>> extends TraceCheck<L> {

	private SequenceTraceCheck(final IPredicate precondition, final IPredicate postcondition,
			final Counterexample<L> counterexample, final IUltimateServiceProvider services,
			final CfgSmtToolkit csToolkit, final ManagedScript solver) {
		super(precondition, postcondition, Collections.emptySortedMap(),
				new DefaultTransFormulas<>(counterexample, precondition, postcondition, Collections.emptySortedMap(),
						csToolkit.getOldVarsAssignmentCache(), false),
				services, csToolkit, solver, AssertCodeBlockOrder.NOT_INCREMENTALLY, true, false, true);
	}

	/**
	 * @return whether the program has the sort of Strata's sequences
	 */
	public static boolean isApplicable(final CfgSmtToolkit csToolkit) {
		final HistoryRecordingScript script =
				HistoryRecordingScript.extractHistoryRecordingScript(csToolkit.getManagedScript().getScript());
		if (script == null) {
			return false;
		}
		final ISmtDeclarable sort = script.getSymbolTable().get(SequenceScriptor.SEQUENCE_SORT);
		return sort instanceof DeclarableSortSymbol && ((DeclarableSortSymbol) sort).getArity() == 1;
	}

	/**
	 * Checks the trace with a new solver, which has ended when this method returns.
	 *
	 * @return an execution of the trace, or null if none was found, which does not mean that there is none
	 */
	public static <L extends IIcfgTransition<?>> IProgramExecution<L, Term> findExecution(final IPredicate precondition,
			final IPredicate postcondition, final Counterexample<L> counterexample,
			final IUltimateServiceProvider services, final CfgSmtToolkit csToolkit, final ILogger logger) {
		final String command =
				ExternalSolver.Z3_NO_MBQI.getSolverCommand(services.getProgressMonitorService().remainingTime());
		final Script script;
		try {
			script = new HistoryRecordingScript(
					new SequenceScriptor(command, logger, services, "Sequences", null));
		} catch (final IOException e) {
			throw new IllegalStateException("Unable to start " + command, e);
		}
		final SequenceTraceCheck<L> check;
		try {
			script.setOption(":produce-models", true);
			script.setLogic(ExternalSolver.Z3_NO_MBQI.getDefaultLogic());
			csToolkit.getSmtFunctionsAndAxioms().transferAllSymbols(script);
			check = new SequenceTraceCheck<>(precondition, postcondition, counterexample, services, csToolkit,
					new ManagedScript(services, script));
		} finally {
			script.exit();
		}
		if (check.isCorrect() == LBool.SAT) {
			return check.getRcfgProgramExecution();
		}
		final TraceCheckReasonUnknown reason = check.getTraceCheckReasonUnknown();
		if (reason.getExceptionHandlingCategory() == ExceptionHandlingCategory.UNKNOWN) {
			throw new IllegalStateException("Trace check with sequences of Z3 failed", reason.getException());
		}
		logger.info("No execution found with sequences of Z3: %s", reason.getReason());
		return null;
	}
}
