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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction;

import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Objects;
import java.util.Set;
import java.util.function.Function;

import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.translation.IProgramExecution;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.TermClassifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.DeclarableFunctionSymbol;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.AbstractCegarLoop.Result;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TAPreferences;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.preferences.TraceAbstractionPreferenceInitializer;

/**
 * Second round of the analysis for programs with quantifiers.
 * <p>
 * In the first round, Z3 runs without model-based quantifier instantiation (MBQI) and answers unknown soon where it would
 * otherwise search for a model without end. All error locations that can be decided this way get their result. The second
 * round is a new CEGAR loop for the undecided error locations, with MBQI and without a time limit of its own.
 * <p>
 * It has to be a new CEGAR loop: after an undecided error trace, the first round excludes all traces that end with the
 * same edge. To refute the undecided trace alone would hence not show that the error location is unreachable.
 *
 * @param <L>
 *            The type of transitions in the analysed program
 */
class MbqiRound<L extends IIcfgTransition<?>> {

	private final IUltimateServiceProvider mServices;
	private final CegarLoopFactory<L> mFactory;

	/**
	 * @param isConcurrent
	 *            whether the program is concurrent, which is not supported
	 * @param createFactory
	 *            creates the factory for the CEGAR loop of the second round, for the preferences of that round
	 */
	MbqiRound(final IUltimateServiceProvider services, final boolean isConcurrent,
			final Function<TAPreferences, CegarLoopFactory<L>> createFactory) {
		if (isConcurrent) {
			throw new UnsupportedOperationException("The setting '"
					+ TraceAbstractionPreferenceInitializer.LABEL_SECOND_ROUND_WITH_MBQI
					+ "' is not supported for concurrent programs");
		}
		if (!getBoolean(services, TraceAbstractionPreferenceInitializer.LABEL_Z3_WITHOUT_MBQI_FOR_QUANTIFIERS)) {
			throw new UnsupportedOperationException("The setting '"
					+ TraceAbstractionPreferenceInitializer.LABEL_SECOND_ROUND_WITH_MBQI + "' requires the setting '"
					+ TraceAbstractionPreferenceInitializer.LABEL_Z3_WITHOUT_MBQI_FOR_QUANTIFIERS + "'");
		}
		mServices = services.registerPreferenceLayer(getClass(), Activator.PLUGIN_ID);
		final IPreferenceProvider prefs = mServices.getPreferenceProvider(Activator.PLUGIN_ID);
		prefs.put(TraceAbstractionPreferenceInitializer.LABEL_Z3_WITHOUT_MBQI_FOR_QUANTIFIERS, false);
		mFactory = createFactory.apply(new TAPreferences(mServices));
	}

	static boolean isEnabled(final IUltimateServiceProvider services) {
		return getBoolean(services, TraceAbstractionPreferenceInitializer.LABEL_SECOND_ROUND_WITH_MBQI);
	}

	private static boolean getBoolean(final IUltimateServiceProvider services, final String label) {
		return services.getPreferenceProvider(Activator.PLUGIN_ID).getBoolean(label);
	}

	/**
	 * @return services whose preferences switch MBQI on
	 */
	IUltimateServiceProvider getServices() {
		return mServices;
	}

	CegarLoopFactory<L> getCegarLoopFactory() {
		return mFactory;
	}

	/**
	 * @return the error locations with an undecided error trace for which MBQI makes a difference, i.e., the trace, an
	 *         axiom or the definition of a function has a quantifier.
	 */
	Set<IcfgLocation> getUndecidedLocations(final IIcfg<IcfgLocation> icfg,
			final Collection<? extends CegarLoopResult<L>> firstRound) {
		final boolean quantifiersInSymbols = hasQuantifiersInSymbols(icfg.getCfgSmtToolkit());
		final Set<IcfgLocation> result = new LinkedHashSet<>();
		for (final CegarLoopResult<L> clres : firstRound) {
			for (final Entry<IcfgLocation, CegarLoopLocalResult<L>> entry : clres.getResults().entrySet()) {
				final IProgramExecution<L, Term> trace = entry.getValue().getProgramExecution();
				if (entry.getValue().getResult() == Result.UNKNOWN && trace != null
						&& (quantifiersInSymbols || hasQuantifiers(trace))) {
					result.add(entry.getKey());
				}
			}
		}
		return result;
	}

	/**
	 * @return the results that replace the ones of the first round. Neither unknown nor a timeout does.
	 */
	static <L> Map<IcfgLocation, CegarLoopLocalResult<L>> getDecided(final CegarLoopResult<L> secondRound) {
		final Map<IcfgLocation, CegarLoopLocalResult<L>> result = new LinkedHashMap<>();
		for (final Entry<IcfgLocation, CegarLoopLocalResult<L>> entry : secondRound.getResults().entrySet()) {
			if (entry.getValue().getResult() == Result.SAFE || entry.getValue().getResult() == Result.UNSAFE) {
				result.put(entry.getKey(), entry.getValue());
			}
		}
		return result;
	}

	private static boolean hasQuantifiersInSymbols(final CfgSmtToolkit toolkit) {
		final TermClassifier classifier = new TermClassifier();
		classifier.checkTerm(toolkit.getSmtFunctionsAndAxioms().getAxioms().getFormula());
		final HistoryRecordingScript script =
				HistoryRecordingScript.extractHistoryRecordingScript(toolkit.getManagedScript().getScript());
		if (script != null) {
			script.getSymbolTable().values().stream().filter(DeclarableFunctionSymbol.class::isInstance)
					.map(d -> ((DeclarableFunctionSymbol) d).getDefinition()).filter(Objects::nonNull)
					.forEach(classifier::checkTerm);
		}
		return !classifier.getOccuringQuantifiers().isEmpty();
	}

	private static <L extends IIcfgTransition<?>> boolean hasQuantifiers(final IProgramExecution<L, Term> trace) {
		final TermClassifier classifier = new TermClassifier();
		for (int i = 0; i < trace.getLength(); i++) {
			classifier.checkTerm(trace.getTraceElement(i).getTraceElement().getTransformula().getFormula());
		}
		return !classifier.getOccuringQuantifiers().isEmpty();
	}
}
