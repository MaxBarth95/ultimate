/*
 * Copyright (C) 2016 Christian Schilling (schillic@informatik.uni-freiburg.de)
 * Copyright (C) 2017 Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * Copyright (C) 2016-2017 University of Freiburg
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

import java.util.List;
import java.util.function.Supplier;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheck;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrderType;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.taskidentifier.TaskIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck.InterpolationTechnique;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.PathProgramCache;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.assertorder.AssertOrderSupport;

/**
 * Changes the assertion order based on the path program cache to detect and reduce loop unwindings.
 *
 * @author Christian Schilling (schillic@informatik.uni-freiburg.de)
 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 */
public class AssertionOrderModulation<LETTER> {

	/**
	 * The round-robin over all existing (non-oracle) assertion orders. On branch llm-assertion-order this also contains
	 * {@link AssertCodeBlockOrderType#SMT_FEATURE_HEURISTIC} and {@link AssertCodeBlockOrderType#SHUFFLED_SINGLETONS},
	 * which upstream are not part of the round-robin.
	 */
	public static final List<AssertCodeBlockOrderType> DEFAULT_ORDER_TYPES = List.of(
			AssertCodeBlockOrderType.NOT_INCREMENTALLY, AssertCodeBlockOrderType.OUTSIDE_LOOP_FIRST1,
			AssertCodeBlockOrderType.OUTSIDE_LOOP_FIRST2, AssertCodeBlockOrderType.TERMS_WITH_SMALL_CONSTANTS_FIRST,
			AssertCodeBlockOrderType.INSIDE_LOOP_FIRST1, AssertCodeBlockOrderType.MIX_INSIDE_OUTSIDE,
			AssertCodeBlockOrderType.SMT_FEATURE_HEURISTIC, AssertCodeBlockOrderType.SHUFFLED_SINGLETONS);

	/** {@link #DEFAULT_ORDER_TYPES} with the default parameters (used if there is no {@link AssertOrderSupport}). */
	private static final AssertCodeBlockOrder[] DEFAULT_ORDER = DEFAULT_ORDER_TYPES.stream()
			.map(t -> t == AssertCodeBlockOrderType.NOT_INCREMENTALLY ? AssertCodeBlockOrder.NOT_INCREMENTALLY
					: new AssertCodeBlockOrder(t))
			.toArray(AssertCodeBlockOrder[]::new);

	private final AssertCodeBlockOrder[] mOrder;
	private final boolean mRepeatLast;
	private final ILogger mLogger;
	private final PathProgramCache<LETTER> mPathProgramCache;
	private final AssertOrderSupport<?> mSupport;
	private final Supplier<String> mPathProgramSupplier;

	// What the last call of get(...) decided; used for the assertion order log.
	private int mLastSighting = -1;
	private InterpolationTechnique mLastTechnique;
	private AssertCodeBlockOrder mLastOrder;

	public AssertionOrderModulation(final PathProgramCache<LETTER> pathProgramCache, final ILogger logger) {
		this(pathProgramCache, logger, DEFAULT_ORDER);
	}

	public AssertionOrderModulation(final PathProgramCache<LETTER> pathProgramCache, final ILogger logger,
			final AssertCodeBlockOrder... order) {
		this(pathProgramCache, logger, null, null, order);
	}

	/**
	 * @param support
	 *            the shared state for assertion orders (modulation sequence, oracle, log), or null
	 * @param pathProgramSupplier
	 *            constructs the path program of the counterexample as Boogie text (for the oracle), or null
	 * @param order
	 *            the order list of the strategy module; if empty, the configured modulation sequence or (if none is
	 *            configured) {@link #DEFAULT_ORDER} is used
	 */
	public AssertionOrderModulation(final PathProgramCache<LETTER> pathProgramCache, final ILogger logger,
			final AssertOrderSupport<?> support, final Supplier<String> pathProgramSupplier,
			final AssertCodeBlockOrder... order) {
		mPathProgramCache = pathProgramCache;
		mLogger = logger;
		mSupport = support;
		mPathProgramSupplier = pathProgramSupplier;
		if (order != null && order.length > 0) {
			mOrder = order;
			mRepeatLast = false;
		} else if (support != null && support.getSequence() != null) {
			mOrder = support.getSequence();
			mRepeatLast = support.sequenceRepeatsLast();
		} else if (support != null) {
			// all existing orders; SMT_FEATURE_HEURISTIC with the parameters from the settings
			mOrder = support.toOrders(DEFAULT_ORDER_TYPES);
			mRepeatLast = false;
		} else {
			mOrder = DEFAULT_ORDER;
			mRepeatLast = false;
		}
	}

	/**
	 * Get the assertion order to use based on the current state of the {@link PathProgramCache}.
	 *
	 * TODO Should this take into account the control configuration sequence as well as the word?
	 *
	 * @param counterexample
	 *            counterexample
	 * @param interpolationTechnique
	 *            interpolation technique
	 * @return which assertion order to use
	 */
	@SuppressWarnings({ "unchecked", "rawtypes" })
	public AssertCodeBlockOrder get(final Counterexample<LETTER> counterexample,
			final InterpolationTechnique interpolationTechnique) {

		final int count = mPathProgramCache.getPathProgramCount(counterexample.getWord());
		final int index = toIndex(count - 1);
		final int oldIndex = toIndex(count - 2);

		final AssertCodeBlockOrder oldOrder = getOrder(interpolationTechnique, oldIndex);
		AssertCodeBlockOrder newOrder = getOrder(interpolationTechnique, index);
		if (!oldOrder.toString().equals(newOrder.toString())) {
			mLogger.info("Changing assertion order to " + newOrder);
		} else {
			mLogger.info("Keeping assertion order " + newOrder);
		}
		if (mSupport != null && newOrder.getAssertCodeBlockOrderType().isOracleOrder()) {
			final Supplier<String> pathProgram = mPathProgramSupplier == null ? () -> null : mPathProgramSupplier;
			newOrder = ((AssertOrderSupport) mSupport).resolve(newOrder, (Counterexample) counterexample, count,
					pathProgram);
		}
		mLastSighting = count;
		mLastTechnique = interpolationTechnique;
		mLastOrder = newOrder;
		return newOrder;
	}

	/**
	 * Report the trace check of a strategy module that used the order returned by the last call of
	 * {@link #get(Counterexample, InterpolationTechnique)}: to the history of the oracle and to the assertion order
	 * log.
	 */
	@SuppressWarnings("unchecked")
	public <L extends IIcfgTransition<?>> void reportTraceCheck(final IUltimateServiceProvider services,
			final IIcfg<?> icfg, final TaskIdentifier task, final Counterexample<L> counterexample, final String module,
			final ITraceCheck<?> traceCheck) {
		if (mSupport == null || mLastSighting < 0) {
			return;
		}
		((AssertOrderSupport<L>) mSupport).reportTraceCheck(services, icfg, task, counterexample, module, mLastTechnique,
				mLastSighting, mLastOrder, traceCheck);
	}

	private int toIndex(final int count) {
		if (count <= 0) {
			return 0;
		}
		if (mRepeatLast) {
			return Math.min(count, mOrder.length - 1);
		}
		return count % mOrder.length;
	}

	private AssertCodeBlockOrder getOrder(final InterpolationTechnique interpolationTechnique, final int index) {
		if (interpolationTechnique == null) {
			// if we do not compute interpolants, there is no need to assert incrementally
			return AssertCodeBlockOrder.NOT_INCREMENTALLY;
		}

		return switch (interpolationTechnique) {
		case Craig_NestedInterpolation:
		case PDR:
			yield AssertCodeBlockOrder.NOT_INCREMENTALLY;
		case Craig_TreeInterpolation:
		case ForwardPredicates:
		case BackwardPredicates:
		case FPandBP:
		case FPandBPonlyIfFpWasNotPerfect:
		case PathInvariants:
			yield mOrder[index];
		};
	}
}
