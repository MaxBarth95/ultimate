/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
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
package de.uni_freiburg.informatik.ultimate.lib.kinduction;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.ErrorMarker;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem.StepVars;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PureSubstitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * The queries of k-induction on a {@link PcTransitionSystem}: the base and the step case for some {@code k},
 * strengthened by invariants at loop heads. {@link KInduction} asks them, and the probation of the invariant supplier
 * asks the very same ones on its own solver, to find out whether an invariant makes them slow.
 * <p>
 * Everything that declares a constant happens in {@link #prepare}, which has to be called before the {@code push} of a
 * query: constants declared inside a scope are forgotten by the solver on {@code pop}, but not by the constant cache.
 * <p>
 * All steps but the last of a query occur in every query of a larger {@code k}, so they can stay in the solver: with
 * {@code keepStepsInSolver}, {@link #prepare} asserts them once, outside of any scope, each as an implication from a
 * guard, and a query asserts just the guards of its steps. The step terms are not kept here then. Whoever else uses the
 * solver does not assert the guards, so these steps do not constrain it.
 *
 * @param <STATE>
 *            the state type of the transition system's nodes
 * @author Max Barth (Max.Barth@lmu.de)
 */
public final class KInductionQuery<STATE> {

	/** The two queries of k-induction. */
	public enum Kind {
		/**
		 * Is {@code pc = FINAL} reached first after exactly {@code k} transitions from {@code pc = INIT}? Asked for
		 * {@code k = 1, 2, ...}, this finds every error within {@code k}.
		 */
		BASE,
		/** Can {@code k} transitions from a non-INIT state without error reach an error? UNSAT: inductive. */
		STEP,
		/**
		 * The forward condition: are there {@code k} transitions from {@code pc = INIT} that do not reach FINAL? UNSAT:
		 * every run ends or reaches an error within {@code k}, see {@link KInductionQuery#prepareForward}.
		 */
		FORWARD
	}

	/**
	 * A step term as it is sent to the solver, with its DAG size and the edges the system left out when it was built,
	 * see {@link PcTransitionSystem#restrictTo}.
	 */
	private record StepTerm(Term term, long dagSize, BitSet disabledEdges) {
	}

	/**
	 * An invariant of a loop head, with the program variables it mentions.
	 *
	 * @param term
	 *            a state predicate over the program variables' term variables
	 * @param vars
	 *            the program variables of {@code term}, with their term variables
	 */
	public record Invariant(Term term, Map<IProgramVar, TermVariable> vars) {
	}

	/** Steps that the same queries use: behind one guard in the solver, or here until a query asserts them. */
	private final class StepGroup {
		private final String mGuardName;
		private final List<StepTerm> mSteps = new ArrayList<>();
		private Term mGuard;

		private StepGroup(final String guardName) {
			mGuardName = guardName;
		}

		private void add(final StepTerm step) {
			if (!mKeepStepsInSolver) {
				mSteps.add(step);
				return;
			}
			if (mGuard == null) {
				mMgdScript.declareFun(mLock, mGuardName, new Sort[0], SmtSortUtils.getBoolSort(mMgdScript));
				mGuard = mMgdScript.getScript().term(mGuardName);
			}
			// Not SmtUtils.implies, which would flatten the DAG of the step.
			mMgdScript.assertTerm(mLock, mMgdScript.getScript().term("=>", mGuard, step.term()));
			mAssertedDagSize += step.dagSize();
		}

		/**
		 * Asserts the first {@code count} steps of this group. With the steps in the solver, that means all of them.
		 */
		private void assertSteps(final int count) {
			if (mKeepStepsInSolver) {
				if (mGuard != null) {
					mMgdScript.assertTerm(mLock, mGuard);
				}
				return;
			}
			for (final StepTerm step : mSteps.subList(0, count)) {
				assertStep(step);
			}
		}
	}

	private final PcTransitionSystem<STATE> mSystem;
	private final ManagedScript mMgdScript;
	private final Object mLock;
	private final StepVars mConstants;
	private final boolean mKeepStepsInSolver;
	/** The first step of the base case for {@code k > 1}: the transitions from INIT into anything but FINAL. */
	private final StepGroup mBaseCaseStart;
	/** The first step of the step case for {@code k > 1}, which starts in a state that is not INIT. */
	private final StepGroup mStepCaseStart;
	/** Steps {@code 1, 2, ...} of both queries: the transitions neither from INIT nor into FINAL. */
	private final StepGroup mMiddle;
	/** By index, the edges each step of {@link #mStepCaseStart} and {@link #mMiddle} left out when it was built. */
	private final List<BitSet> mMiddleDisabledEdges = new ArrayList<>();
	private BitSet mBaseCaseStartDisabledEdges;
	/** How many steps from neither INIT nor into FINAL there are, including that of {@link #mStepCaseStart}. */
	private int mNumMiddleSteps;
	private boolean mBaseCaseStartBuilt;
	private long mLastMiddleStepDagSize;
	/** The transitions of a query's last step, from anywhere but INIT into FINAL, at {@link #mLastStepIndex}. */
	private StepTerm mLastStep;
	private int mLastStepIndex = -1;
	/** {@link #mLastStep} as the base case asks it: the same unless it has to say which error state it reaches. */
	private StepTerm mBaseCaseLastStep;
	/** Which error states a query looks for and how a model names one, null for all of them, unnamed. */
	private final ErrorMarker<STATE, ?> mErrorMarker;
	/** The transitions from INIT into FINAL: the base case for {@code k = 1}. */
	private StepTerm mOnlyStep;
	private long mAssertedDagSize;
	private final Map<TermVariable, IProgramVar> mVarOfTermVariable = new HashMap<>();

	/**
	 * @param lock
	 *            the owner of {@code mgdScript}'s lock, held by the caller while it asks queries
	 * @param constants
	 *            the constants of the unrolled steps, in {@code mgdScript}
	 * @param keepStepsInSolver
	 *            whether steps stay in the solver between queries, see the class javadoc. Then {@code k} must not
	 *            decrease from one query to the next, and {@link #solverRestarted} has to be called after a restart.
	 */
	public KInductionQuery(final PcTransitionSystem<STATE> system, final ManagedScript mgdScript, final Object lock,
			final StepVars constants, final boolean keepStepsInSolver) {
		this(system, mgdScript, lock, constants, keepStepsInSolver, "", null);
	}

	/**
	 * @param guardSuffix
	 *            makes the names of the guards of {@code keepStepsInSolver} unique, so that this query can replace
	 *            another one on the same solver, see {@link #retire}
	 * @param errorMarker
	 *            which error states the queries look for, and how the model of a base case names the one it reaches;
	 *            null for all of them, unnamed. If it leaves one out later, {@link #errorStatesChanged} has to be
	 *            called.
	 */
	public KInductionQuery(final PcTransitionSystem<STATE> system, final ManagedScript mgdScript, final Object lock,
			final StepVars constants, final boolean keepStepsInSolver, final String guardSuffix,
			final ErrorMarker<STATE, ?> errorMarker) {
		mErrorMarker = errorMarker;
		mBaseCaseStart = new StepGroup("ki_guard_base_start" + guardSuffix);
		mStepCaseStart = new StepGroup("ki_guard_step_start" + guardSuffix);
		mMiddle = new StepGroup("ki_guard_middle" + guardSuffix);
		mSystem = system;
		mMgdScript = mgdScript;
		mLock = lock;
		mConstants = constants;
		mKeepStepsInSolver = keepStepsInSolver;
		for (final IProgramVar pv : system.getVars()) {
			mVarOfTermVariable.put(pv.getTermVariable(), pv);
		}
	}

	/**
	 * @return the DAG size of the last step from the middle of a run built so far, 0 if there is none
	 */
	public long getLastStepDagSize() {
		return mLastMiddleStepDagSize;
	}

	/** @return the DAG sizes of all step terms ever sent to the solver, counted each time one was sent */
	public long getAssertedDagSize() {
		return mAssertedDagSize;
	}

	/**
	 * @return the program variables of {@code invariant} with their term variables, or {@code null} if it mentions a
	 *         variable that occurs in no transition of the system, which k-induction cannot use
	 */
	public Map<IProgramVar, TermVariable> variablesOf(final Term invariant) {
		final Map<IProgramVar, TermVariable> used = new LinkedHashMap<>();
		for (final TermVariable tv : invariant.getFreeVars()) {
			final IProgramVar pv = mVarOfTermVariable.get(tv);
			if (pv == null) {
				return null;
			}
			used.put(pv, tv);
		}
		return used;
	}

	/**
	 * Declares everything the query for {@code k} needs: the steps up to {@code k}, the pc constants and the
	 * invariants. Must be called before the {@code push} of the query.
	 *
	 * @param invariants
	 *            pc node of a loop head -> its invariant
	 * @return the invariant assertions for the states {@code 0..k}
	 */
	public List<Term> prepare(final int k, final Map<Integer, Invariant> invariants) {
		while (mNumMiddleSteps < k - 1) {
			final StepTerm step = stepTerm(mNumMiddleSteps, false, false);
			mLastMiddleStepDagSize = step.dagSize();
			if (mNumMiddleSteps < mMiddleDisabledEdges.size()) {
				// sent again after a solver restart
				mMiddleDisabledEdges.set(mNumMiddleSteps, step.disabledEdges());
			} else {
				mMiddleDisabledEdges.add(step.disabledEdges());
			}
			(mNumMiddleSteps == 0 ? mStepCaseStart : mMiddle).add(step);
			mNumMiddleSteps++;
		}
		if (mLastStepIndex != k - 1) {
			mLastStep = lastStepTerm(k - 1, false, false);
			mBaseCaseLastStep = k > 1 && mErrorMarker != null && mErrorMarker.isNeeded()
					? lastStepTerm(k - 1, false, true)
					: mLastStep;
			mLastStepIndex = k - 1;
		}
		if (k == 1 && mOnlyStep == null) {
			mOnlyStep = lastStepTerm(0, true, true);
		}
		if (k > 1) {
			mOnlyStep = null;
			if (!mBaseCaseStartBuilt) {
				final StepTerm start = stepTerm(0, true, false);
				mBaseCaseStart.add(start);
				mBaseCaseStartDisabledEdges = start.disabledEdges();
				mBaseCaseStartBuilt = true;
			}
		}
		return invariantAssertions(k, invariants);
	}

	/**
	 * Declares what the forward condition for {@code k} needs, which are the first {@code k} steps of the base case of
	 * {@code k + 1}: so it has to be asked right after that base case, before the next {@link #prepare}. Must be called
	 * before the {@code push} of the query.
	 * <p>
	 * If the forward condition for {@code k} is unsat, no run from INIT takes {@code k} transitions without reaching
	 * FINAL. A run that ends, or is cut off, at a state that is no pc value takes no transition there: only FINAL has a
	 * stutter. With the base cases {@code 1..k} unsat as well, no run reaches an error at all.
	 *
	 * @param invariants
	 *            pc node of a loop head -> its invariant
	 * @return the invariant assertions for the states {@code 0..k}
	 */
	public List<Term> prepareForward(final int k, final Map<Integer, Invariant> invariants) {
		if (k < 1 || mNumMiddleSteps != k || !mBaseCaseStartBuilt) {
			throw new IllegalStateException("the forward condition for k=" + k
					+ " is only defined right after the base case of k+1, but the steps are those of k="
					+ (mNumMiddleSteps + 1));
		}
		return invariantAssertions(k, invariants);
	}

	/** @return the invariant assertions for the states {@code 0..k}, see {@link #prepare} */
	private List<Term> invariantAssertions(final int k, final Map<Integer, Invariant> invariants) {
		for (int j = 0; j <= k; j++) {
			mConstants.pc(j);
		}
		final List<Term> result = new ArrayList<>();
		final Script script = mMgdScript.getScript();
		for (final Map.Entry<Integer, Invariant> entry : invariants.entrySet()) {
			for (int j = 0; j <= k; j++) {
				final Map<Term, Term> substitution = new HashMap<>();
				for (final Map.Entry<IProgramVar, TermVariable> var : entry.getValue().vars().entrySet()) {
					substitution.put(var.getValue(), mConstants.var(var.getKey(), j));
				}
				final Term instantiated = PureSubstitution.apply(mMgdScript, substitution, entry.getValue().term());
				final Term atHead =
						SmtUtils.binaryEquality(script, mConstants.pc(j), mSystem.pcValue(script, entry.getKey()));
				result.add(SmtUtils.implies(script, atHead, instantiated));
			}
		}
		return result;
	}

	private StepTerm stepTerm(final int idx, final boolean fromInit, final boolean intoFinal) {
		final Term term = mSystem.step(idx, mConstants, mMgdScript, fromInit, intoFinal);
		return new StepTerm(term, PcTransitionSystem.dagSize(term), mSystem.getDisabledEdges());
	}

	/** A step into FINAL. Only that of a base case says which error state it reaches. */
	private StepTerm lastStepTerm(final int idx, final boolean fromInit, final boolean baseCase) {
		if (mErrorMarker == null) {
			return stepTerm(idx, fromInit, true);
		}
		final Term term = mSystem.step(idx, mConstants, mMgdScript, fromInit, true,
				baseCase ? mErrorMarker::baseCondition : mErrorMarker::stepCondition);
		return new StepTerm(term, PcTransitionSystem.dagSize(term), mSystem.getDisabledEdges());
	}

	/**
	 * The error marker leaves out more error states than before, so the next {@link #prepare} builds the steps into
	 * FINAL again. They are never kept in the solver, and no other step ends in an error state.
	 */
	public void errorStatesChanged() {
		mLastStepIndex = -1;
		mOnlyStep = null;
	}

	/**
	 * The edges step {@code j} of the base case for {@code k} left out when it was built. The system may have been
	 * restricted further since, see {@link PcTransitionSystem#restrictTo}, so a step built before has fewer, and its
	 * model may take an edge that is left out by now. Only defined right after {@link #prepare} for {@code k}.
	 *
	 * @return the edges to pass to
	 *         {@link PcTransitionSystem#getChainOfStep(int, int, int, StepVars, ManagedScript, java.util.function.Predicate, BitSet, java.util.function.Predicate)}
	 */
	public BitSet disabledEdgesOfBaseCaseStep(final int j, final int k) {
		if (j < 0 || j >= k || mLastStepIndex != k - 1) {
			throw new IllegalArgumentException(
					"There is no step " + j + " of the base case for k=" + k + ", the last step built is for k="
							+ (mLastStepIndex + 1));
		}
		if (j == k - 1) {
			return (k == 1 ? mOnlyStep : mBaseCaseLastStep).disabledEdges();
		}
		return j == 0 ? mBaseCaseStartDisabledEdges : mMiddleDisabledEdges.get(j);
	}

	/**
	 * Takes the steps this query kept in the solver out of it for good, because another query replaces it: asserts the
	 * negation of each guard, so that the solver can drop the steps behind it. Must be called outside of any
	 * {@code push}, and this query must not be asked any more.
	 */
	public void retire() {
		if (!mKeepStepsInSolver) {
			return;
		}
		final Script script = mMgdScript.getScript();
		for (final StepGroup group : List.of(mBaseCaseStart, mStepCaseStart, mMiddle)) {
			if (group.mGuard != null) {
				mMgdScript.assertTerm(mLock, SmtUtils.not(script, group.mGuard));
			}
		}
	}

	/**
	 * The solver was restarted with the declarations and the stack it had but no assertions, so the next
	 * {@link #prepare} has to send the steps again. The guards were declared and stay.
	 */
	public void solverRestarted() {
		mNumMiddleSteps = 0;
		mBaseCaseStartBuilt = false;
	}

	/**
	 * Asserts the query of {@code kind} for {@code k}. Must be called inside the query's {@code push}, after
	 * {@link #prepare}, or after {@link #prepareForward} for {@link Kind#FORWARD}.
	 * <p>
	 * The base and the step case ask for a run that reaches FINAL exactly at its end, so each step holds only the transitions that
	 * can be taken at its place. That FINAL is not reached earlier, and that the step case does not start in INIT, is
	 * therefore implied. Nothing is lost by the base case not looking for an earlier error: the queries of smaller
	 * {@code k} have ruled that out already.
	 *
	 * @param invariantAssertions
	 *            what {@link #prepare} or {@link #prepareForward} returned for {@code k}
	 */
	public void assertQuery(final Kind kind, final int k, final List<Term> invariantAssertions) {
		final Script script = mMgdScript.getScript();
		final Term init = mSystem.pcValue(script, PcTransitionSystem.INIT);
		final Term fin = mSystem.pcValue(script, PcTransitionSystem.FINAL);
		if (kind == Kind.FORWARD) {
			// Step 0 from INIT into anything but FINAL, then steps that are neither from INIT nor into FINAL: k
			// transitions without an error, and no constraint on where the last one ends.
			mMgdScript.assertTerm(mLock, SmtUtils.binaryEquality(script, mConstants.pc(0), init));
			mBaseCaseStart.assertSteps(1);
			mMiddle.assertSteps(k - 1);
			for (final Term invariant : invariantAssertions) {
				mMgdScript.assertTerm(mLock, invariant);
			}
			return;
		}
		assert !mKeepStepsInSolver || mNumMiddleSteps == k - 1 : "k must not decrease with the steps in the solver";
		if (kind == Kind.BASE) {
			mMgdScript.assertTerm(mLock, SmtUtils.binaryEquality(script, mConstants.pc(0), init));
		}
		if (kind == Kind.BASE && k == 1) {
			assertStep(mOnlyStep);
		} else {
			if (k > 1) {
				(kind == Kind.BASE ? mBaseCaseStart : mStepCaseStart).assertSteps(1);
				mMiddle.assertSteps(k - 2);
			}
			assertStep(kind == Kind.BASE ? mBaseCaseLastStep : mLastStep);
		}
		mMgdScript.assertTerm(mLock, SmtUtils.binaryEquality(script, mConstants.pc(k), fin));
		for (final Term invariant : invariantAssertions) {
			mMgdScript.assertTerm(mLock, invariant);
		}
	}

	private void assertStep(final StepTerm step) {
		mMgdScript.assertTerm(mLock, step.term());
		mAssertedDagSize += step.dagSize();
	}
}
