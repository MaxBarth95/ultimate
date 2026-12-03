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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.assertorder;

import java.io.IOException;
import java.util.HashSet;
import java.util.Set;

import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.taskidentifier.TaskIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderReport;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TraceDescriptions;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.InterpolationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheckStatisticsDefinitions;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramDumper;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramDumper.InputMode;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.TaCheckAndRefinementPreferences;
import de.uni_freiburg.informatik.ultimate.util.statistics.IStatisticsDataProvider;

/**
 * State and services for assertion orders that is shared by all
 * {@link de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.AssertionOrderModulation}s
 * of one {@link de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.StrategyFactory},
 * i.e., of one CEGAR loop: the assertion order log (and, later, the assertion order oracle).
 *
 * @param <L>
 *            letter type
 */
public class AssertOrderSupport<L extends IIcfgTransition<?>> {

	public static final String RECORD_TRACE_CHECK = "tracecheck";
	public static final String RECORD_TRACE = "trace";
	public static final String RECORD_PATH_PROGRAM = "pathprogram";

	private final ILogger mLogger;
	private final String mLogFile;
	private final boolean mLogPathPrograms;

	/** (path-program key, sighting) pairs whose trace was already logged. */
	private final Set<String> mLoggedTraces = new HashSet<>();
	/** path-program keys whose Boogie path program was already logged. */
	private final Set<String> mLoggedPathPrograms = new HashSet<>();

	public AssertOrderSupport(final ILogger logger, final TaCheckAndRefinementPreferences<L> prefs) {
		mLogger = logger;
		mLogFile = prefs.getAssertOrderLogFile();
		mLogPathPrograms = prefs.isAssertOrderLogPathPrograms();
	}

	public boolean isLogEnabled() {
		return mLogFile != null;
	}

	/**
	 * Log one trace check (if the log is on). Called once per strategy module, after its trace check (and its
	 * interpolant computation) has finished.
	 *
	 * @param sighting
	 *            how often the path program of the counterexample has been seen, including this time
	 * @param requestedOrder
	 *            the order that the assertion order modulation chose for this module
	 */
	public synchronized void logTraceCheck(final IUltimateServiceProvider services, final IIcfg<?> icfg,
			final TaskIdentifier task, final Counterexample<L> counterexample, final String module,
			final InterpolationTechnique technique, final int sighting, final AssertCodeBlockOrder requestedOrder,
			final ITraceCheck<?> traceCheck) {
		if (!isLogEnabled()) {
			return;
		}
		try {
			final String key = TraceDescriptions.pathProgramKey(counterexample.getWord());
			if (sighting >= 2 && mLoggedTraces.add(key + "#" + sighting)) {
				final JsonObject trace = new JsonObject();
				trace.addProperty("type", RECORD_TRACE);
				trace.addProperty("task", String.valueOf(task));
				trace.addProperty("key", key);
				trace.addProperty("sighting", sighting);
				trace.add("positions", AssertOrderLog.traceToJson(TraceDescriptions.describeTrace(counterexample)));
				AssertOrderLog.append(mLogFile, trace);
			}
			if (sighting >= 2 && mLogPathPrograms && mLoggedPathPrograms.add(key)) {
				logPathProgram(services, icfg, task, counterexample, key);
			}
			AssertOrderLog.append(mLogFile, constructTraceCheckRecord(task, counterexample, module, technique,
					sighting, requestedOrder, traceCheck, key));
		} catch (final IOException e) {
			mLogger.warn("Could not write assertion order log " + mLogFile + ": " + e.getMessage());
		} catch (final ToolchainCanceledException e) {
			throw e;
		} catch (final RuntimeException e) {
			// the log must never break the verification
			mLogger.warn("Could not log trace check for the assertion order log: " + e);
		}
	}

	private static <L extends IIcfgTransition<?>> JsonObject constructTraceCheckRecord(final TaskIdentifier task,
			final Counterexample<L> counterexample, final String module, final InterpolationTechnique technique,
			final int sighting, final AssertCodeBlockOrder requestedOrder, final ITraceCheck<?> traceCheck,
			final String key) {
		final JsonObject record = new JsonObject();
		record.addProperty("type", RECORD_TRACE_CHECK);
		record.addProperty("task", String.valueOf(task));
		record.addProperty("key", key);
		record.addProperty("sighting", sighting);
		record.addProperty("module", module);
		record.addProperty("technique", technique == null ? null : technique.toString());
		record.addProperty("requestedOrder", requestedOrder == null ? null : requestedOrder.toString());
		record.addProperty("length", counterexample.getWord().length());
		record.addProperty("result", String.valueOf(traceCheck.isCorrect()));

		final AssertOrderReport report =
				traceCheck instanceof final TraceCheck<?> tc ? tc.getAssertOrderReport() : null;
		if (report != null) {
			record.addProperty("order", report.order());
			record.add("batches", AssertOrderLog.batchesToJson(report.batches()));
			record.addProperty("checkSat", report.checkSats());
			record.addProperty("asserted", report.assertedPositions());
			record.addProperty("assertedResult", String.valueOf(report.result()));
			record.addProperty("oracleReason", report.oracleReason());
		}
		final IStatisticsDataProvider stats = traceCheck.getStatistics();
		for (final TraceCheckStatisticsDefinitions def : new TraceCheckStatisticsDefinitions[] {
				TraceCheckStatisticsDefinitions.PerfectInterpolantSequences,
				TraceCheckStatisticsDefinitions.InterpolantComputations,
				TraceCheckStatisticsDefinitions.SatisfiabilityAnalysisTime,
				TraceCheckStatisticsDefinitions.InterpolantComputationTime,
				TraceCheckStatisticsDefinitions.ConjunctsInSsa, TraceCheckStatisticsDefinitions.ConjunctsInUnsatCore,
				TraceCheckStatisticsDefinitions.AssertOrderOracleTime }) {
			if (stats != null && stats.getKeys().contains(def.toString())) {
				final Object value = stats.getValue(def.toString());
				if (value instanceof final Number number) {
					record.addProperty(def.toString(), number);
				}
			}
		}
		return record;
	}

	private void logPathProgram(final IUltimateServiceProvider services, final IIcfg<?> icfg,
			final TaskIdentifier task, final Counterexample<L> counterexample, final String key) throws IOException {
		final String boogie;
		try {
			boogie = PathProgramDumper.toBoogieString(icfg, services, counterexample.getWord(), InputMode.ICFG);
		} catch (final ToolchainCanceledException e) {
			throw e;
		} catch (final RuntimeException e) {
			mLogger.warn("Could not construct path program " + key + " for the assertion order log: " + e);
			return;
		}
		final JsonObject record = new JsonObject();
		record.addProperty("type", RECORD_PATH_PROGRAM);
		record.addProperty("task", String.valueOf(task));
		record.addProperty("key", key);
		record.addProperty("boogie", boogie);
		AssertOrderLog.append(mLogFile, record);
	}
}
