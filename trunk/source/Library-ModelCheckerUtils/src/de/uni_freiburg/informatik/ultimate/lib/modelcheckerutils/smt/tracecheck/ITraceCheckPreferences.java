/*
 * Copyright (C) 2018 Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 * Copyright (C) 2018 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfg;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SMTFeatureExtractionTermClassifier.ScoringMethod;

/**
 * {@link ITraceCheckPreferences} describes types that provide all options that are of interest to the various
 * {@link ITraceCheck} implementations.
 *
 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
 *
 */
public interface ITraceCheckPreferences {

	/**
	 * Unsatisfiable core mode.
	 */
	public enum UnsatCores {
		IGNORE, STATEMENT_LEVEL, CONJUNCT_LEVEL
	}

	/**
	 * Code block assertion order. Determines in which order the different codeblocks of a trace are asserted during a
	 * trace check.
	 */
	public enum AssertCodeBlockOrderType {
		/**
		 * Assert all codeblocks at once.
		 */
		NOT_INCREMENTALLY,

		/**
		 * Assert in two steps. First, assert all codeblocks that do not occur in the first loop of the trace. Second,
		 * assert the rest.
		 */
		OUTSIDE_LOOP_FIRST1,

		/**
		 * Assert codeblocks according to their "depth". Codeblocks outside of loops have depth 0, codeblocks within a
		 * loop have depth i + 1 where i is the depth of the loop codeblock.
		 *
		 * Assert all codeblocks in the order of their depth starting with depth 0.
		 */
		OUTSIDE_LOOP_FIRST2,

		/**
		 * Similar to {@link AssertCodeBlockOrderType#OUTSIDE_LOOP_FIRST2}, but in reverse order (start with the deepest
		 * codeblocks).
		 */
		INSIDE_LOOP_FIRST1,

		/**
		 * Similar to {@link AssertCodeBlockOrderType#OUTSIDE_LOOP_FIRST2} and
		 * {@link AssertCodeBlockOrderType#INSIDE_LOOP_FIRST1} in that it also uses the depth of a codeblock. This
		 * setting alternates between depths, starting with depth 0, then asserting the maximal depth, then depth 1,
		 * etc.
		 */
		MIX_INSIDE_OUTSIDE,

		/**
		 * Assert in two steps: First terms with small constants (currently, terms that contain constants smaller than
		 * 10), then the rest.
		 */
		TERMS_WITH_SMALL_CONSTANTS_FIRST,

		/**
		 * Use the SMT feature heuristic together with additional parameters.
		 */
		SMT_FEATURE_HEURISTIC,

		/**
		 * See {@link AssertOrderShuffledSingletons}
		 */
		SHUFFLED_SINGLETONS,

		/**
		 * Assert last the initialization, the statements that fix a variable to a literal value, and the pure guards at
		 * repeated locations (what only counting needs). See AssertOrderRelationalCore.
		 */
		RELATIONAL_CORE,

		/**
		 * Assert first the suffix of the trace from the last loop iteration on (last guard, exit, error check). See
		 * AssertOrderSuffix.
		 */
		SUFFIX,

		/**
		 * Assert first every statement that does not fix a variable to a literal value (e.g. {@code i := 0}) and is not
		 * part of the initialization procedure, then the rest. Unlike {@link #RELATIONAL_CORE} it keeps the guards in
		 * the first batch, so a bound argument that relates a counter to its guard stays possible while the counting
		 * reason (which needs the start values) is not available. Found from an LLM answer on {@code sum_10x0-1}. It
		 * works on whole positions: a position that holds both a guard and a literal assignment goes to the last
		 * batch with its guard, so it is not perfect on {@code nested_5}/{@code nested_6}; see
		 * {@link #CONSTANTS_LAST_CONJUNCTS}. See AssertOrderConstantsLast.
		 */
		CONSTANTS_LAST,

		/**
		 * Conjunct-level variant of {@link #CONSTANTS_LAST}: assert first every conjunct of the SSA that is not an
		 * equality between a variable and an integer literal (e.g. {@code x = 5}, {@code 5 = x}, {@code x = -5}) and
		 * is not part of the initialization procedure, then the rest. CONSTANTS_LAST moves whole positions, so a
		 * position such as {@code assume a < 6; b := 0} goes last together with its guard; this order keeps the guard
		 * {@code a < 6} in the first batch and moves only {@code b = 0}. If the first batch would be empty, all
		 * conjuncts are asserted in one batch. It is asserted like an answer for {@link #LLM_CONJUNCT_ORDER} (conjunct
		 * by conjunct where the trace check asserts conjuncts, projected to positions for Craig interpolation) and
		 * gives the batches of the Python oracle constants_last_oracle.py run with LLM_CONJUNCT_ORDER, which proved
		 * {@code nested_5} and {@code nested_6} in 6 and 7 iterations. See AssertOrderConstantsLastConjuncts.
		 */
		CONSTANTS_LAST_CONJUNCTS,

		/**
		 * Assert first the thin data-dependence slice of the error condition (the assignments the error variables
		 * depend on, and the guards on relevant variables only), then the wide slice (plus the guards of sliced
		 * positions and the guards that mention relevant variables), then the rest. A counter that only controls how
		 * often a loop runs is not in the thin slice, so its counting reason is asserted only if the slice is
		 * satisfiable. Ported from the Python prototype error_slice_oracle.py (designed for tworeasons.c). See
		 * AssertOrderErrorSlice.
		 */
		ERROR_SLICE,

		/**
		 * Assert first the positions without a guard, the error check and the guards outside loops, then the guards
		 * inside loop runs, then the guards of loop exit edges. A counting reason always needs a guard that compares
		 * the counter with its bound, a relational reason often needs none, so every guard-free reason is exposed
		 * before any counting reason. Ported from the Python prototype guards_last_oracle.py. See
		 * AssertOrderGuardsLast.
		 */
		GUARDS_LAST,

		/**
		 * Assert suffixes of the trace that double in length (in loop-head visits) from the error backward: first the
		 * last loop iteration with the exit and the error check (as {@link #SUFFIX}), then 1, 2, 4, ... more
		 * iterations, at most 10 batches, the initialization last. Finds a local reason that spans several iterations
		 * with O(log n) check-sat calls, without the initialization that a counting reason needs. Ported from the
		 * Python prototype growing_suffix_oracle.py. See AssertOrderGrowingSuffix.
		 */
		GROWING_SUFFIX,

		/**
		 * Assert one top-level loop at a time from the last loop backward (first the last loop with the error check,
		 * then the code before it, then the previous loop, ...; at most 10 batches), the initialization last. Exposes
		 * the reason that needs the fewest earlier phases, so the counting reasons of earlier loops and of the
		 * initialization stay out. For a single loop this is "initialization last". Ported from the Python prototype
		 * loop_by_loop_oracle.py. See AssertOrderLoopByLoop.
		 */
		LOOP_BY_LOOP,

		/**
		 * Ask an assertion order oracle (e.g. an LLM) to pick one of the other orders (the candidates are configured
		 * in the settings).
		 */
		LLM_PICK_EXISTING,

		/**
		 * Ask an assertion order oracle (e.g. an LLM) for batches of trace positions. The answer is repaired and
		 * completed: invalid and duplicate positions are dropped and all positions it does not name are asserted as
		 * the last batch, so the trace check stays sound and complete for any answer.
		 */
		LLM_LETTER_ORDER,

		/**
		 * Like {@link #LLM_LETTER_ORDER}, but the batches consist of conjuncts of the SSA formulas of the trace
		 * positions.
		 */
		LLM_CONJUNCT_ORDER,
		;

		/**
		 * @return true iff this order asks an assertion order oracle
		 */
		public boolean isOracleOrder() {
			return this == LLM_PICK_EXISTING || this == LLM_LETTER_ORDER || this == LLM_CONJUNCT_ORDER;
		}
	}

	public enum SmtFeatureHeuristicPartitioningType {
		FIXED_NUM_PARTITIONS, THRESHOLD
	}

	/**
	 * Container that holds all settings related to {@link AssertCodeBlockOrderType}.
	 *
	 * @author Daniel Dietsch (dietsch@informatik.uni-freiburg.de)
	 *
	 */
	public class AssertCodeBlockOrder {

		public static final SmtFeatureHeuristicPartitioningType DEF_PARTITIONING_STRATEGY =
				SmtFeatureHeuristicPartitioningType.FIXED_NUM_PARTITIONS;
		public static final ScoringMethod DEF_SCORING_METHOD = ScoringMethod.NUM_FUNCTIONS;
		public static final int DEF_NUM_PARTITIONS = 4;
		public static final double DEF_SCORE_THRESHOLD = 0.75;
		public static final AssertCodeBlockOrder NOT_INCREMENTALLY =
				new AssertCodeBlockOrder(AssertCodeBlockOrderType.NOT_INCREMENTALLY);

		private final AssertCodeBlockOrderType mAssertCodeBlockOrderType;
		private final SmtFeatureHeuristicPartitioningType mSmtFeatureHeuristicPartitioningType;
		private final ScoringMethod mSmtFeatureHeuristicScoringMethod;
		private final int mSmtFeatureHeuristicNumPartitions;
		private final double mSmtFeatureHeuristicThreshold;

		public AssertCodeBlockOrder(final AssertCodeBlockOrderType assertCodeBlockOrderType) {
			mAssertCodeBlockOrderType = assertCodeBlockOrderType;
			mSmtFeatureHeuristicPartitioningType = DEF_PARTITIONING_STRATEGY;
			mSmtFeatureHeuristicScoringMethod = DEF_SCORING_METHOD;
			mSmtFeatureHeuristicNumPartitions = DEF_NUM_PARTITIONS;
			mSmtFeatureHeuristicThreshold = DEF_SCORE_THRESHOLD;
		}

		public AssertCodeBlockOrder(final AssertCodeBlockOrderType assertCodeBlockOrderType,
				final SmtFeatureHeuristicPartitioningType smtFeatureHeuristicPartitioningType,
				final ScoringMethod smtFeatureHeuristicScoringMethod, final int smtFeatureHeuristicNumPartitions,
				final double smtFeatureHeuristicThreshold) {
			mAssertCodeBlockOrderType = assertCodeBlockOrderType;
			mSmtFeatureHeuristicPartitioningType = smtFeatureHeuristicPartitioningType;
			mSmtFeatureHeuristicScoringMethod = smtFeatureHeuristicScoringMethod;
			mSmtFeatureHeuristicNumPartitions = smtFeatureHeuristicNumPartitions;
			mSmtFeatureHeuristicThreshold = smtFeatureHeuristicThreshold;
		}

		public AssertCodeBlockOrderType getAssertCodeBlockOrderType() {
			return mAssertCodeBlockOrderType;
		}

		public SmtFeatureHeuristicPartitioningType getSmtFeatureHeuristicPartitioningType() {
			return mSmtFeatureHeuristicPartitioningType;
		}

		public ScoringMethod getSmtFeatureHeuristicScoringMethod() {
			return mSmtFeatureHeuristicScoringMethod;
		}

		public int getSmtFeatureHeuristicNumPartitions() {
			return mSmtFeatureHeuristicNumPartitions;
		}

		public double getSmtFeatureHeuristicThreshold() {
			return mSmtFeatureHeuristicThreshold;
		}

		@Override
		public String toString() {
			if (mAssertCodeBlockOrderType != AssertCodeBlockOrderType.SMT_FEATURE_HEURISTIC) {
				return mAssertCodeBlockOrderType.toString();
			}
			switch (mSmtFeatureHeuristicPartitioningType) {
			case FIXED_NUM_PARTITIONS:
				return String.format("%s (partitioning type %s, %s partitions)", mAssertCodeBlockOrderType.toString(),
						mSmtFeatureHeuristicPartitioningType.toString(),
						String.valueOf(mSmtFeatureHeuristicNumPartitions));
			case THRESHOLD:
				return String.format("%s (partitioning type %s, threshold %s)", mAssertCodeBlockOrderType.toString(),
						mSmtFeatureHeuristicPartitioningType.toString(), String.valueOf(mSmtFeatureHeuristicThreshold));
			default:
				return String.format("%s (unknown partitioning type %s)", mAssertCodeBlockOrderType.toString(),
						mSmtFeatureHeuristicPartitioningType.toString());
			}
		}

	}

	boolean getUseSeparateSolverForTracechecks();

	AssertCodeBlockOrder getAssertCodeBlockOrder();

	String getPathOfDumpedScript();

	boolean getDumpSmtScriptToFile();

	boolean getUseWeakestPreconditionForPathInvariants();

	boolean getUseAbstractInterpretation();

	boolean getUseVarsFromUnsatCore();

	boolean getUseNonlinearConstraints();

	IIcfg<?> getIcfgContainer();

	boolean getUseLiveVariables();

	UnsatCores getUnsatCores();

	SimplificationTechnique getSimplificationTechnique();

	CfgSmtToolkit getCfgSmtToolkit();

	boolean collectInterpolantStatistics();

	boolean computeCounterexample();

}
