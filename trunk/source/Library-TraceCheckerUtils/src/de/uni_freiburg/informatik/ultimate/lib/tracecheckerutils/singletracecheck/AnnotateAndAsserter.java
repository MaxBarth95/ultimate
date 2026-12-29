/*
 * Copyright (C) 2012-2015 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2014-2015 Betim Musa (musab@informatik.uni-freiburg.de)
 * Copyright (C) 2024 Frank Schüssele (schuessf@informatik.uni-freiburg.de)
 * Copyright (C) 2012-2024 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.singletracecheck;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrderType;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.Counterexample;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.TraceCheckerUtils;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderConstantsLast;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderConstantsLastConjuncts;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderErrorSlice;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderGrowingSuffix;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderGuardsLast;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderInsideLoopFirst1;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderLoopByLoop;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderMixInsideOutside;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderNotIncrementally;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderOutsideLoopFirst1;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderOutsideLoopFirst2;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderRelationalCore;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderReport;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderShuffledSingletons;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderSmallConstantsFirst;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderSmtFeatureHeuristic;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.AssertOrderSuffix;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.IAssertOrder;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.ConjunctId;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswerRepair;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswerRepair.Repaired;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleMode;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleRequest;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TraceDescriptions;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * This class implements the possibility to partially (and in different order) annotate and assert the statements of a
 * trace in order to get better interpolants.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * @author Betimt Musa (musab@informatik.uni-freiburg.de)
 * @author Frank Schüssele (schuessf@informatik.uni-freiburg.de)
 */

public class AnnotateAndAsserter<L extends IAction> {
	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;

	private final ManagedScript mMgdScriptTc;

	private LBool mSatisfiable;
	private final NestedFormulas<L, Term, Term> mSSA;
	private ModifiableNestedFormulas<L, Term, Term> mAnnotSSA;

	private final AnnotateAndAssertCodeBlocks<L> mAnnotateAndAssertCodeBlocks;

	private final TraceCheckStatisticsGenerator mTcbg;

	private final AssertCodeBlockOrder mAssertCodeBlocksOrder;
	private int mCheckSat;
	private int mAssertedStatements;
	private AssertOrderReport mAssertOrderReport;

	public AnnotateAndAsserter(final ManagedScript mgdScriptTc, final NestedFormulas<L, Term, Term> nestedSSA,
			final AnnotateAndAssertCodeBlocks<L> aaacb, final TraceCheckStatisticsGenerator tcbg,
			final AssertCodeBlockOrder assertCodeBlocksOrder, final IUltimateServiceProvider services) {
		mServices = services;
		mLogger = mServices.getLoggingService().getLogger(TraceCheckerUtils.PLUGIN_ID);
		mMgdScriptTc = mgdScriptTc;
		mSSA = nestedSSA;
		mAnnotateAndAssertCodeBlocks = aaacb;
		mTcbg = tcbg;
		mAssertCodeBlocksOrder = assertCodeBlocksOrder;
		mCheckSat = 0;
		mAssertedStatements = 0;
		buildAnnotatedSsaAndAssertTerms();
	}

	private void buildAnnotatedSsaAndAssertTerms() {
		mAnnotSSA = new ModifiableNestedFormulas<>(mSSA.getCounterexample(), new TreeMap<Integer, Term>());

		mAnnotSSA.setPrecondition(mAnnotateAndAssertCodeBlocks.annotateAndAssertPrecondition());
		mAnnotSSA.setPostcondition(mAnnotateAndAssertCodeBlocks.annotateAndAssertPostcondition());

		// Report benchmark
		mTcbg.reportNewCodeBlocks(mSSA.getCounterexample().length());

		final OrderDecision decision = decideOrder();
		final List<Set<Integer>> partitions = decision.partitions();

		mLogger.info(String.format("Assert order %s partitioned %s statements into %s equivalence classes.",
				decision.usedOrder(), mSSA.getCounterexample().length(), partitions.size()));
		mSatisfiable = decision.conjunctBatches() == null ? annotateAndAssert(mSSA.getTrace(), partitions)
				: annotateAndAssertConjuncts(mSSA.getTrace(), decision.conjunctBatches());
		mLogger.info(String.format("Assert order %s issued %s check-sat command(s) and asserted %s of %s statements.",
				mAssertCodeBlocksOrder, mCheckSat, mAssertedStatements, mSSA.getCounterexample().length()));
		mLogger.info("Conjunction of SSA is " + mSatisfiable);
		mAssertOrderReport = new AssertOrderReport(decision.usedOrder(), mAssertCodeBlocksOrder.toString(),
				partitions, mCheckSat, mAssertedStatements, mSSA.getCounterexample().length(), mSatisfiable,
				decision.reason());
	}

	/**
	 * The batches to assert, the name of the order that produced them, and the oracle's reason (if any). For
	 * conjunct-level orders, conjunctBatches holds the batches and partitions their projection to positions (a
	 * position may then occur in several batches); otherwise conjunctBatches is null.
	 */
	private record OrderDecision(List<Set<Integer>> partitions, String usedOrder, String reason,
			List<Set<ConjunctId>> conjunctBatches) {
		OrderDecision(final List<Set<Integer>> partitions, final String usedOrder, final String reason) {
			this(partitions, usedOrder, reason, null);
		}
	}

	private OrderDecision decideOrder() {
		final Counterexample<L> counterexample = mSSA.getCounterexample();
		final AssertCodeBlockOrderType type = mAssertCodeBlocksOrder.getAssertCodeBlockOrderType();
		if (!type.isOracleOrder()) {
			return decideFixedOrder(mAssertCodeBlocksOrder, mAssertCodeBlocksOrder.toString(), null);
		}
		if (!(mAssertCodeBlocksOrder instanceof final OracleAssertCodeBlockOrder oracleOrder)) {
			return fallback(type, AssertCodeBlockOrder.NOT_INCREMENTALLY, "no assertion order oracle configured", null);
		}

		final OracleMode mode = oracleOrder.getMode();
		final OracleRequest request = new OracleRequest(mode, oracleOrder.getContext(),
				TraceDescriptions.describeTrace(counterexample),
				mode == OracleMode.CONJUNCT ? describeConjuncts() : null);
		final OracleAnswer answer;
		mTcbg.start(TraceCheckStatisticsDefinitions.AssertOrderOracleTime.toString());
		try {
			answer = oracleOrder.getOracle().ask(request);
		} finally {
			mTcbg.stop(TraceCheckStatisticsDefinitions.AssertOrderOracleTime.toString());
		}
		mTcbg.reportAssertOrderOracleCall();
		if (answer == null || answer.isFailure()) {
			return fallback(type, oracleOrder.getFallback(), answer == null ? "no answer" : answer.error(), null);
		}

		final int length = counterexample.length();
		switch (mode) {
		case PICK: {
			final AssertCodeBlockOrderType chosen = parseChoice(answer.choice());
			final List<String> candidates = oracleOrder.getContext().candidates();
			if (chosen == null || chosen.isOracleOrder()
					|| candidates != null && !candidates.isEmpty() && !candidates.contains(chosen.toString())) {
				return fallback(type, oracleOrder.getFallback(), "invalid choice " + answer.choice(),
						answer.reason());
			}
			final AssertCodeBlockOrder chosenOrder = new AssertCodeBlockOrder(chosen);
			return decideFixedOrder(chosenOrder, type + "->" + chosenOrder, answer.reason());
		}
		case LETTER: {
			final Repaired<Integer> repaired = OracleAnswerRepair.repairLetterBatches(answer.batches(), length);
			mTcbg.reportAssertOrderOracleRepairs(repaired.repairs(), repaired.completed());
			logRepairs(type, repaired);
			return new OrderDecision(repaired.batches(), type.toString(), answer.reason());
		}
		case CONJUNCT:
			return decideConjunctOrder(answer.conjunctBatches(), type.toString(), answer.reason(), type);
		default:
			throw new AssertionError("unknown oracle mode " + mode);
		}
	}

	/**
	 * The decision for a non-oracle order, which is given directly, picked by an oracle, or used as fallback. A
	 * conjunct-level order ({@link AssertCodeBlockOrderType#CONSTANTS_LAST_CONJUNCTS}) takes the same path as an
	 * answer for {@link AssertCodeBlockOrderType#LLM_CONJUNCT_ORDER}; all other orders partition the positions.
	 */
	private OrderDecision decideFixedOrder(final AssertCodeBlockOrder order, final String usedOrder,
			final String reason) {
		if (order.getAssertCodeBlockOrderType() == AssertCodeBlockOrderType.CONSTANTS_LAST_CONJUNCTS) {
			return decideConjunctOrder(
					AssertOrderConstantsLastConjuncts.conjunctBatches(mSSA.getTrace(), mSSA::getFormulaFromNonCallPos),
					usedOrder, reason, null);
		}
		return new OrderDecision(getAssertOrder(order).partition(mSSA.getCounterexample()), usedOrder, reason);
	}

	/**
	 * Repair and complete raw conjunct batches. If this trace check asserts conjuncts, they are asserted conjunct by
	 * conjunct; otherwise (e.g., Craig interpolation, which asserts whole positions) each position is asserted in the
	 * batch of its first named conjunct.
	 *
	 * @param oracleType
	 *            the oracle order whose answer the batches are (its repairs are reported), or null if the batches
	 *            come from a deterministic order
	 */
	private OrderDecision decideConjunctOrder(final List<List<ConjunctId>> rawBatches, final String usedOrder,
			final String reason, final AssertCodeBlockOrderType oracleType) {
		if (mAnnotateAndAssertCodeBlocks instanceof AnnotateAndAssertConjunctsOfCodeBlocks) {
			final Repaired<ConjunctId> repaired =
					OracleAnswerRepair.repairConjunctBatches(rawBatches, conjunctsPerPosition());
			reportRepairs(oracleType, repaired);
			final List<Set<Integer>> positions = new ArrayList<>();
			for (final Set<ConjunctId> batch : repaired.batches()) {
				final Set<Integer> batchPositions = new TreeSet<>();
				batch.forEach(id -> batchPositions.add(id.pos()));
				positions.add(batchPositions);
			}
			return new OrderDecision(positions, usedOrder, reason, repaired.batches());
		}
		final Repaired<Integer> repaired = OracleAnswerRepair.repairLetterBatches(
				OracleAnswerRepair.projectToPositions(rawBatches), mSSA.getCounterexample().length());
		reportRepairs(oracleType, repaired);
		return new OrderDecision(repaired.batches(), usedOrder + " (projected to positions)", reason);
	}

	private void reportRepairs(final AssertCodeBlockOrderType oracleType, final Repaired<?> repaired) {
		if (oracleType != null) {
			mTcbg.reportAssertOrderOracleRepairs(repaired.repairs(), repaired.completed());
			logRepairs(oracleType, repaired);
		}
	}

	private OrderDecision fallback(final AssertCodeBlockOrderType requested, final AssertCodeBlockOrder fallback,
			final String why, final String reason) {
		mLogger.warn(String.format("Assertion order oracle gave no usable answer for %s (%s); using %s", requested,
				why, fallback));
		mTcbg.reportAssertOrderOracleFallback();
		return decideFixedOrder(fallback, requested + "->fallback " + fallback, reason == null ? why : reason);
	}

	private void logRepairs(final AssertCodeBlockOrderType type, final Repaired<?> repaired) {
		if (repaired.repairs() > 0 || repaired.completed() > 0) {
			mLogger.info(String.format("Repaired the answer for %s: %s elements or batches dropped, %s appended",
					type, repaired.repairs(), repaired.completed()));
		}
	}

	private static AssertCodeBlockOrderType parseChoice(final String choice) {
		if (choice == null) {
			return null;
		}
		try {
			return AssertCodeBlockOrderType.valueOf(choice.trim());
		} catch (final IllegalArgumentException e) {
			return null;
		}
	}

	/**
	 * The conjuncts of each trace position as text, numbered as {@link SmtUtils#getConjuncts(Term)} numbers them.
	 * Call positions are listed as one element (their three assignments are asserted together).
	 */
	private List<List<String>> describeConjuncts() {
		final NestedWord<L> trace = mSSA.getTrace();
		final List<List<String>> result = new ArrayList<>(trace.length());
		for (int i = 0; i < trace.length(); i++) {
			if (trace.isCallPosition(i)) {
				result.add(List.of(String.valueOf(trace.getSymbol(i))));
			} else {
				final List<String> conjuncts = new ArrayList<>();
				for (final Term conjunct : SmtUtils.getConjuncts(mSSA.getFormulaFromNonCallPos(i))) {
					conjuncts.add(conjunct.toString());
				}
				result.add(conjuncts);
			}
		}
		return result;
	}

	private IAssertOrder<L> getAssertOrder(final AssertCodeBlockOrder order) {
		return switch (order.getAssertCodeBlockOrderType()) {
		case LLM_PICK_EXISTING, LLM_LETTER_ORDER, LLM_CONJUNCT_ORDER, CONSTANTS_LAST_CONJUNCTS ->
			throw new AssertionError("oracle and conjunct-level orders are handled by decideOrder: "
					+ order.getAssertCodeBlockOrderType());
		case NOT_INCREMENTALLY -> new AssertOrderNotIncrementally<>();
		case OUTSIDE_LOOP_FIRST1 -> new AssertOrderOutsideLoopFirst1<>();
		case OUTSIDE_LOOP_FIRST2 -> new AssertOrderOutsideLoopFirst2<>();
		case INSIDE_LOOP_FIRST1 -> new AssertOrderInsideLoopFirst1<>();
		case MIX_INSIDE_OUTSIDE -> new AssertOrderMixInsideOutside<>();
		case TERMS_WITH_SMALL_CONSTANTS_FIRST -> new AssertOrderSmallConstantsFirst<>();
		case SMT_FEATURE_HEURISTIC -> new AssertOrderSmtFeatureHeuristic<>(order.getSmtFeatureHeuristicScoringMethod(),
				order.getSmtFeatureHeuristicNumPartitions(), order.getSmtFeatureHeuristicThreshold(),
				order.getSmtFeatureHeuristicPartitioningType(), mLogger);
		case SHUFFLED_SINGLETONS -> new AssertOrderShuffledSingletons<>();
		case RELATIONAL_CORE -> new AssertOrderRelationalCore<>();
		case SUFFIX -> new AssertOrderSuffix<>();
		case CONSTANTS_LAST -> new AssertOrderConstantsLast<>();
		case ERROR_SLICE -> new AssertOrderErrorSlice<>();
		case GUARDS_LAST -> new AssertOrderGuardsLast<>();
		case GROWING_SUFFIX -> new AssertOrderGrowingSuffix<>();
		case LOOP_BY_LOOP -> new AssertOrderLoopByLoop<>();
		};
	}

	/**
	 * The number of conjuncts per position, as {@link #describeConjuncts()} numbers them.
	 */
	private int[] conjunctsPerPosition() {
		final NestedWord<L> trace = mSSA.getTrace();
		final int[] result = new int[trace.length()];
		for (int i = 0; i < trace.length(); i++) {
			result[i] = trace.isCallPosition(i) ? 1 : SmtUtils.getConjuncts(mSSA.getFormulaFromNonCallPos(i)).length;
		}
		return result;
	}

	/**
	 * Conjunct-level counterpart of {@link #annotateAndAssert}: asserts batch by batch the named conjuncts of each
	 * batch, stops at the first UNSAT. Call positions are asserted as a whole. A position of the annotated SSA can be
	 * set only once, so each non-call position is set at the end to the conjunction of its asserted named conjuncts;
	 * positions without asserted conjuncts stay null, like positions that a letter-level order did not reach.
	 */
	private LBool annotateAndAssertConjuncts(final NestedWord<? extends IAction> trace,
			final List<Set<ConjunctId>> batches) {
		final AnnotateAndAssertConjunctsOfCodeBlocks<L> asserter =
				(AnnotateAndAssertConjunctsOfCodeBlocks<L>) mAnnotateAndAssertCodeBlocks;
		final Map<Integer, List<Term>> assertedAtNonCall = new TreeMap<>();
		final Set<Integer> touchedPositions = new HashSet<>();
		int assertedConjuncts = 0;
		LBool sat = null;
		boolean isFirstIteration = true;
		try {
			for (final Set<ConjunctId> batch : batches) {
				final Map<Integer, SortedSet<Integer>> byPosition = new TreeMap<>();
				for (final ConjunctId id : batch) {
					byPosition.computeIfAbsent(id.pos(), x -> new TreeSet<>()).add(id.conjunct());
				}
				final Set<Integer> calls = new TreeSet<>();
				int newPositions = 0;
				for (final Entry<Integer, SortedSet<Integer>> entry : byPosition.entrySet()) {
					final int pos = entry.getKey();
					if (touchedPositions.add(pos)) {
						newPositions++;
					}
					assertedConjuncts += entry.getValue().size();
					if (trace.isCallPosition(pos)) {
						calls.add(pos);
					} else {
						assertedAtNonCall.computeIfAbsent(pos, x -> new ArrayList<>())
								.addAll(asserter.annotateAndAssertConjunctsOfNonCall(pos, entry.getValue()));
					}
				}
				// asserts the calls of this batch, and the pending contexts with the first batch
				buildAnnotatedSsaAndAssertTermsWithPriorizedOrder(trace, calls, isFirstIteration);
				mAssertedStatements += newPositions;
				mCheckSat++;
				sat = mMgdScriptTc.getScript().checkSat();
				mTcbg.reportNewCheckSat();
				mTcbg.reportNewAssertedCodeBlocks(newPositions);
				if (sat == LBool.UNSAT) {
					break;
				}
				isFirstIteration = false;
			}
		} finally {
			for (final Entry<Integer, List<Term>> entry : assertedAtNonCall.entrySet()) {
				mAnnotSSA.setFormulaAtNonCallPos(entry.getKey(),
						SmtUtils.and(mMgdScriptTc.getScript(), entry.getValue().toArray(new Term[0])));
			}
		}
		int totalConjuncts = 0;
		for (final int n : conjunctsPerPosition()) {
			totalConjuncts += n;
		}
		mLogger.info(String.format("Conjunct-level assertion asserted %s of %s conjuncts.", assertedConjuncts,
				totalConjuncts));
		return sat;
	}

	private LBool annotateAndAssert(final NestedWord<? extends IAction> trace, final List<Set<Integer>> partitions) {
		LBool sat = null;
		boolean isFirstIteration = true;
		for (final Set<Integer> partition : partitions) {
			buildAnnotatedSsaAndAssertTermsWithPriorizedOrder(trace, partition, isFirstIteration);
			mAssertedStatements += partition.size();
			mCheckSat++;
			sat = mMgdScriptTc.getScript().checkSat();
			// Report benchmarks
			mTcbg.reportNewCheckSat();
			mTcbg.reportNewAssertedCodeBlocks(partition.size());
			if (sat == LBool.UNSAT) {
				return sat;
			}
			isFirstIteration = false;
		}
		return sat;
	}

	/**
	 * Annotate and assert every statement <i>i</i> from the given trace, such that <i>i</i> is an element of the given
	 * integer set stmtsToAssert.
	 */
	private void buildAnnotatedSsaAndAssertTermsWithPriorizedOrder(final NestedWord<? extends IAction> trace,
			final Set<Integer> stmtsToAssert, final boolean assertPendingContexts) {
		for (final Integer i : stmtsToAssert) {
			if (trace.isCallPosition(i)) {
				mAnnotSSA.setGlobalVarAssignmentAtPos(i,
						mAnnotateAndAssertCodeBlocks.annotateAndAssertGlobalVarAssignemntCall(i));
				mAnnotSSA.setLocalVarAssignmentAtPos(i,
						mAnnotateAndAssertCodeBlocks.annotateAndAssertLocalVarAssignemntCall(i));
				mAnnotSSA.setOldVarAssignmentAtPos(i,
						mAnnotateAndAssertCodeBlocks.annotateAndAssertOldVarAssignemntCall(i));
			} else {
				mAnnotSSA.setFormulaAtNonCallPos(i, mAnnotateAndAssertCodeBlocks.annotateAndAssertNonCall(i));
			}
		}

		if (assertPendingContexts) {
			// Number that the pending context. The first pending context has
			// number -2, the second -3, the third -4, ...
			// (the number -1 is reserved for the precondition)
			int pendingContextCode = -1 - mSSA.getTrace().getPendingReturns().size();
			for (final Integer positionOfPendingReturn : mSSA.getTrace().getPendingReturns().keySet()) {
				assert trace.isPendingReturn(positionOfPendingReturn);
				{
					final Term annotated = mAnnotateAndAssertCodeBlocks
							.annotateAndAssertPendingContext(positionOfPendingReturn, pendingContextCode);
					mAnnotSSA.setPendingContext(positionOfPendingReturn, annotated);
				}
				{
					final Term annotated =
							mAnnotateAndAssertCodeBlocks.annotateAndAssertLocalVarAssignemntPendingContext(
									positionOfPendingReturn, pendingContextCode);
					mAnnotSSA.setLocalVarAssignmentAtPos(positionOfPendingReturn, annotated);
				}
				{
					final Term annotated = mAnnotateAndAssertCodeBlocks.annotateAndAssertOldVarAssignemntPendingContext(
							positionOfPendingReturn, pendingContextCode);
					mAnnotSSA.setOldVarAssignmentAtPos(positionOfPendingReturn, annotated);
				}
				pendingContextCode++;
			}
		}
	}

	public LBool isInputSatisfiable() {
		return mSatisfiable;
	}

	/**
	 * @return which order was used, which batches were built and how many of them were asserted
	 */
	public AssertOrderReport getAssertOrderReport() {
		return mAssertOrderReport;
	}

	public NestedFormulas<L, Term, Term> getAnnotatedSsa() {
		return mAnnotSSA;
	}

}
