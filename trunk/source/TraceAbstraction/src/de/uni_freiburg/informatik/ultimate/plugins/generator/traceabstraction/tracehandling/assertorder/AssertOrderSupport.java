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
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.function.Supplier;

import com.google.gson.JsonArray;
import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrderType;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.taskidentifier.TaskIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderReport;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.IAssertOrderOracle;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleContext;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleHistoryEntry;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TraceDescriptions;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TracePosition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.interpolant.IInterpolatingTraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.InterpolationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.LoopCoverageAnalysis.LocationCoverage;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.InterpolatingTraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheckSpWp;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.TraceCheckStatisticsDefinitions;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramDumper;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramDumper.InputMode;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.TaCheckAndRefinementPreferences;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.TaCheckAndRefinementPreferences.TaAssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.util.statistics.IStatisticsDataProvider;

/**
 * State and services for assertion orders that is shared by all
 * {@link de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.AssertionOrderModulation}s
 * of one {@link de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.StrategyFactory},
 * i.e., of one CEGAR loop: the configured modulation sequence, the assertion order oracle, the history of trace
 * checks per path program (for the oracle), and the assertion order log.
 *
 * @param <L>
 *            letter type
 */
public class AssertOrderSupport<L extends IIcfgTransition<?>> {

	public static final String RECORD_TRACE_CHECK = "tracecheck";
	public static final String RECORD_TRACE = "trace";
	public static final String RECORD_PATH_PROGRAM = "pathprogram";

	private final ILogger mLogger;
	private final AssertOrderSettings mSettings;
	private final AssertCodeBlockOrder mBaseOrder;
	private final String mLogFile;
	private final boolean mLogPathPrograms;
	private IAssertOrderOracle mOracle;

	/** trace checks per path-program key, for the oracle's history */
	private final Map<String, List<OracleHistoryEntry>> mHistory = new HashMap<>();
	/** Boogie path program per path-program key */
	private final Map<String, String> mPathPrograms = new HashMap<>();

	/** (path-program key, sighting) pairs whose trace was already logged. */
	private final Set<String> mLoggedTraces = new HashSet<>();
	/** path-program keys whose Boogie path program was already logged. */
	private final Set<String> mLoggedPathPrograms = new HashSet<>();

	public AssertOrderSupport(final ILogger logger, final TaCheckAndRefinementPreferences<L> prefs) {
		mLogger = logger;
		mSettings = prefs.getAssertOrderSettings();
		mBaseOrder = prefs.getAssertCodeBlockOrder();
		mLogFile = mSettings.logFile();
		mLogPathPrograms = mSettings.logPathPrograms();
	}

	/**
	 * @return the configured modulation sequence, or null if the strategies' default lists are used
	 */
	public boolean sequenceRepeatsLast() {
		return mSettings.sequenceRepeatsLast();
	}

	/** The given order types as orders; {@code SMT_FEATURE_HEURISTIC} gets the parameters from the settings. */
	public AssertCodeBlockOrder[] toOrders(final List<AssertCodeBlockOrderType> types) {
		return types.stream().map(this::toOrder).toArray(AssertCodeBlockOrder[]::new);
	}

	public AssertCodeBlockOrder[] getSequence() {
		if (mSettings.sequence().isEmpty()) {
			return null;
		}
		return mSettings.sequence().stream().map(this::toOrder).toArray(AssertCodeBlockOrder[]::new);
	}

	/**
	 * If the given order is an oracle order, attach the oracle and what is known about the path program; otherwise
	 * return the order unchanged.
	 *
	 * @param pathProgramSupplier
	 *            constructs the Boogie path program of the counterexample (only called if configured)
	 */
	public synchronized AssertCodeBlockOrder resolve(final AssertCodeBlockOrder order,
			final Counterexample<L> counterexample, final int sighting, final Supplier<String> pathProgramSupplier) {
		final AssertCodeBlockOrderType type = order.getAssertCodeBlockOrderType();
		if (!type.isOracleOrder() || order instanceof OracleAssertCodeBlockOrder) {
			return order;
		}
		final String key = TraceDescriptions.pathProgramKey(counterexample.getWord());
		final List<OracleHistoryEntry> history = new ArrayList<>();
		for (final OracleHistoryEntry entry : mHistory.getOrDefault(key, Collections.emptyList())) {
			// only earlier sightings, so that all modules of this sighting send the same request
			if (entry.sighting() < sighting) {
				history.add(entry);
			}
		}
		String pathProgram = null;
		if (mSettings.oracleIncludesPathProgram()) {
			pathProgram = mPathPrograms.computeIfAbsent(key, k -> constructPathProgram(pathProgramSupplier, k));
		}
		final List<String> candidates =
				mSettings.candidates().stream().map(AssertCodeBlockOrderType::toString).toList();
		final OracleContext context = new OracleContext(key, sighting, candidates, history, pathProgram);
		return new OracleAssertCodeBlockOrder(type, getOracle(), context, toOrder(mSettings.fallback()));
	}

	private String constructPathProgram(final Supplier<String> pathProgramSupplier, final String key) {
		try {
			return pathProgramSupplier.get();
		} catch (final ToolchainCanceledException e) {
			throw e;
		} catch (final RuntimeException e) {
			mLogger.warn("Could not construct path program " + key + " for the assertion order oracle: " + e);
			return null;
		}
	}

	private IAssertOrderOracle getOracle() {
		if (mOracle == null) {
			final RecordedAnswers recorded =
					mSettings.answerFile() == null ? null : new RecordedAnswers(mSettings.answerFile(), mLogger);
			mOracle = switch (mSettings.oracleKind()) {
			case REPLAY_FILE -> new ReplayFileOracle(recorded, mLogger);
			case EXTERNAL_PROCESS -> new ExternalProcessOracle(mSettings.oracleCommand(),
					mSettings.oracleTimeoutSeconds(), recorded, mLogger);
			case RANDOM -> new RandomOracle(mSettings.randomSeed(), mLogger);
			};
		}
		return mOracle;
	}

	private AssertCodeBlockOrder toOrder(final AssertCodeBlockOrderType type) {
		if (type == AssertCodeBlockOrderType.SMT_FEATURE_HEURISTIC) {
			// use the heuristic's parameters from the settings
			return new TaAssertCodeBlockOrder(type, mBaseOrder.getSmtFeatureHeuristicPartitioningType(),
					mBaseOrder.getSmtFeatureHeuristicScoringMethod(), mBaseOrder.getSmtFeatureHeuristicNumPartitions(),
					mBaseOrder.getSmtFeatureHeuristicThreshold());
		}
		if (type == AssertCodeBlockOrderType.NOT_INCREMENTALLY) {
			return AssertCodeBlockOrder.NOT_INCREMENTALLY;
		}
		return new AssertCodeBlockOrder(type);
	}

	public boolean isLogEnabled() {
		return mLogFile != null;
	}

	/**
	 * Record one trace check in the history of its path program and log it (if the log is on). Called once per
	 * strategy module, after its trace check (and its interpolant computation) has finished.
	 *
	 * @param sighting
	 *            how often the path program of the counterexample has been seen, including this time
	 * @param requestedOrder
	 *            the order that the assertion order modulation chose for this module
	 */
	public synchronized void reportTraceCheck(final IUltimateServiceProvider services, final IIcfg<?> icfg,
			final TaskIdentifier task, final Counterexample<L> counterexample, final String module,
			final InterpolationTechnique technique, final int sighting, final AssertCodeBlockOrder requestedOrder,
			final ITraceCheck<?> traceCheck) {
		try {
			final String key = TraceDescriptions.pathProgramKey(counterexample.getWord());
			recordHistory(key, module, sighting, counterexample, traceCheck);
			if (!isLogEnabled()) {
				return;
			}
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

	private void recordHistory(final String key, final String module, final int sighting,
			final Counterexample<L> counterexample, final ITraceCheck<?> traceCheck) {
		final AssertOrderReport report =
				traceCheck instanceof final TraceCheck<?> tc ? tc.getAssertOrderReport() : null;
		if (report == null) {
			return;
		}
		final Object perfect = traceCheck.getStatistics()
				.getValue(TraceCheckStatisticsDefinitions.PerfectInterpolantSequences.toString());
		mHistory.computeIfAbsent(key, k -> new ArrayList<>())
				.add(new OracleHistoryEntry(sighting, module, report.order(), report.tracePositions(),
						report.assertedPositions(), report.checkSats(), perfect instanceof final Integer i && i > 0,
						mSettings.oracleExtendedHistory() ? describeInterpolants(counterexample, traceCheck) : null,
						mSettings.oracleExtendedHistory() ? describeUnsatCore(counterexample, traceCheck) : null,
						mSettings.oracleHistoryBatches() ? report.batches() : null));
	}

	/**
	 * The interpolants that the trace check computed anyway, as "after position i (location): predicate"; null if
	 * there are none.
	 */
	private List<String> describeInterpolants(final Counterexample<L> counterexample,
			final ITraceCheck<?> traceCheck) {
		if (traceCheck instanceof final TraceCheckSpWp<?> spwp) {
			return describeSpWpSequences(counterexample, spwp);
		}
		if (!(traceCheck instanceof final IInterpolatingTraceCheck<?> itc) || itc.isCorrect() != LBool.UNSAT
				|| itc.getInterpolantComputationStatus() == null
				|| !itc.getInterpolantComputationStatus().wasComputationSuccessful()) {
			return null;
		}
		final IPredicate[] interpolants;
		try {
			interpolants = itc.getInterpolants();
		} catch (final RuntimeException | AssertionError e) {
			// some trace checks compute interpolants only on demand; the history must never break the verification
			return null;
		}
		if (interpolants == null) {
			return null;
		}
		final List<TracePosition> trace = TraceDescriptions.describeTrace(counterexample);
		final List<String> result = new ArrayList<>(interpolants.length);
		for (int i = 0; i < interpolants.length && i < trace.size(); i++) {
			result.add("after " + i + " (" + trace.get(i).target() + "): " + interpolants[i].getFormula());
		}
		return result;
	}

	/**
	 * The forward (SP) and backward (WP) sequences that an SP/WP trace check constructed, labelled "SP"/"WP"; null if
	 * it constructed none.
	 */
	private List<String> describeSpWpSequences(final Counterexample<L> counterexample, final TraceCheckSpWp<?> spwp) {
		if (spwp.isCorrect() != LBool.UNSAT) {
			return null;
		}
		final List<TracePosition> trace = TraceDescriptions.describeTrace(counterexample);
		final List<String> result = new ArrayList<>();
		try {
			if (spwp.wasForwardPredicateComputationRequested()) {
				addSequence(result, "SP", spwp.getForwardPredicates(), trace);
			}
			if (spwp.wasBackwardSequenceConstructed()) {
				addSequence(result, "WP", spwp.getBackwardPredicates(), trace);
			}
		} catch (final RuntimeException | AssertionError e) {
			// a sequence was not constructed after all; the history must never break the verification
		}
		return result.isEmpty() ? null : result;
	}

	private static void addSequence(final List<String> result, final String label, final List<IPredicate> predicates,
			final List<TracePosition> trace) {
		for (int i = 0; i < predicates.size() && i < trace.size(); i++) {
			result.add(label + " after " + i + " (" + trace.get(i).target() + "): " + predicates.get(i).getFormula());
		}
	}

	/**
	 * The unsat core, if the trace check obtained one (SP/WP), as "position i (source -> target): conjuncts"; null
	 * otherwise.
	 */
	private List<String> describeUnsatCore(final Counterexample<L> counterexample,
			final ITraceCheck<?> traceCheck) {
		if (!(traceCheck instanceof final TraceCheckSpWp<?> spwp)) {
			return null;
		}
		final SortedMap<Integer, List<String>> core = spwp.getUnsatCorePerPosition();
		if (core == null) {
			return null;
		}
		final List<TracePosition> trace = TraceDescriptions.describeTrace(counterexample);
		final List<String> result = new ArrayList<>(core.size());
		for (final Map.Entry<Integer, List<String>> entry : core.entrySet()) {
			final TracePosition pos = trace.get(entry.getKey());
			result.add(entry.getKey() + " (" + pos.source() + " -> " + pos.target() + "): "
					+ String.join("; ", entry.getValue()));
		}
		return result;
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
		if (stats != null && stats.getKeys()
				.contains(TraceCheckStatisticsDefinitions.InterpolantCoveringCapability.toString())) {
			record.addProperty(TraceCheckStatisticsDefinitions.InterpolantCoveringCapability.toString(), String.valueOf(
					stats.getValue(TraceCheckStatisticsDefinitions.InterpolantCoveringCapability.toString())));
		}
		if (traceCheck instanceof final InterpolatingTraceCheck<?> itc && !itc.getLoopCoverages().isEmpty()) {
			record.add("loopCoverage", loopCoverageToJson(itc.getLoopCoverages()));
		}
		return record;
	}

	/**
	 * Per interpolant sequence (Craig: one; SP/WP: forward, then backward) and repeated location: the pairs of
	 * occurrences and how they are covered, plus the classification closed/vacuous/partial/open.
	 */
	private static JsonArray loopCoverageToJson(final List<Map<String, LocationCoverage>> coverages) {
		final JsonArray result = new JsonArray();
		for (final Map<String, LocationCoverage> ofSequence : coverages) {
			final JsonObject jsonSequence = new JsonObject();
			ofSequence.forEach((location, c) -> {
				final JsonObject entry = new JsonObject();
				entry.addProperty("pairs", c.getPairs());
				entry.addProperty("trivial", c.getTrivial());
				entry.addProperty("trivialTrue", c.getTrivialTrue());
				entry.addProperty("covered", c.getCovered());
				entry.addProperty("refuted", c.getRefuted());
				entry.addProperty("unknown", c.getUnknown());
				entry.addProperty("class", c.getClassification());
				jsonSequence.add(location, entry);
			});
			result.add(jsonSequence);
		}
		return result;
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
