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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.invariants;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.IProgressMonitorService;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcStepComposer;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PureSubstitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SubtermPropertyChecker;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.abduction.AbductEnumerator;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Abduction over one step of the {@link PcTransitionSystem}: what must hold before a step from the pc value {@code n}
 * to the pc value {@code m}, so that a goal holds after it. With {@code T} the composed step from {@code n} to
 * {@code m} over the program variables {@code x} before and fresh variables {@code x'} after it, and a context
 * {@code K} over {@code x} (the invariants known or guessed at {@code n}), the abducts are the formulas ψ over
 * {@code x} with
 *
 * <pre>
 *   K ∧ ψ ⊨ (T ⇒ goal(x'))   and   K ∧ ψ satisfiable,
 * </pre>
 *
 * computed by {@link AbductEnumerator}: {@code x'} and the auxiliary variables of {@code T} are eliminated universally.
 * An abduct is a candidate invariant at the location of {@code n}; nothing here says it is one.
 * <p>
 * Only for integers, reals, bit-vectors and Booleans ({@link #isSupported}), in the goal, the context and the step: no
 * arrays or floats, for which the quantifier elimination of the abduction has nothing to offer.
 * <p>
 * Each abduction has a time limit: quantifier elimination does not always end in reasonable time, e.g. on the step of
 * a loop with hundreds of branches, and the supplier must go on with its other work. An abduction that runs out of time
 * has no abducts.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
final class TransitionAbducer {

	/** Base name of the fresh variables for the values after a step. */
	private static final String POST_NAME = "abdpost";

	private final IUltimateServiceProvider mServices;
	private final ManagedScript mMgdScript;
	private final PcStepComposer<?> mComposer;
	private final long mTimeLimitMillis;
	private int mTimeouts;
	// (from, to) -> whether the step is over supported sorts only
	private final Map<List<Integer>, Boolean> mSupported = new HashMap<>();

	/**
	 * @param composer
	 *            the steps of the system over the script {@code mgdScript}
	 * @param timeLimitMillis
	 *            how long one call of {@link #abduce} may take
	 */
	TransitionAbducer(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final PcStepComposer<?> composer, final long timeLimitMillis) {
		mServices = services;
		mMgdScript = mgdScript;
		mComposer = composer;
		mTimeLimitMillis = timeLimitMillis;
	}

	/** @return how many abductions took longer than the time limit */
	int getTimeouts() {
		return mTimeouts;
	}

	/** @return the pc values with a step into {@code pc} */
	Set<Integer> predecessors(final int pc) {
		return mComposer.predecessors(pc);
	}

	/**
	 * @return true if every subterm of {@code term} is an integer, a real, a bit-vector or a Boolean, the sorts
	 *         abduction is for
	 */
	static boolean isSupported(final Term term) {
		return !new SubtermPropertyChecker(x -> !isSupportedSort(x.getSort())).isSatisfiedBySomeSubterm(term);
	}

	private static boolean isSupportedSort(final Sort sort) {
		return SmtSortUtils.isNumericSort(sort) || SmtSortUtils.isBitvecSort(sort) || SmtSortUtils.isBoolSort(sort);
	}

	/**
	 * @return true if the step from {@code fromPc} to {@code toPc} is over supported sorts only ({@link #isSupported}),
	 *         or if there is no such step
	 */
	boolean supports(final int fromPc, final int toPc) {
		final List<Integer> key = List.of(fromPc, toPc);
		final Boolean known = mSupported.get(key);
		if (known != null) {
			return known;
		}
		final UnmodifiableTransFormula tf = mComposer.between(fromPc, toPc);
		final boolean result = tf == null || isSupported(tf.getFormula());
		mSupported.put(key, result);
		return result;
	}

	/**
	 * @return false if a step from {@code fromPc} to {@code toPc} can end in a state that violates {@code goal},
	 *         whatever held before it; true if it cannot, if there is no such step, or if the solver cannot decide it
	 */
	boolean establishes(final int fromPc, final int toPc, final Term goal) {
		final Step step = step(fromPc, toPc);
		if (step == null) {
			return true;
		}
		final Script script = mMgdScript.getScript();
		final Term violated =
				SmtUtils.and(script, step.formula(), SmtUtils.not(script, step.afterwards(mMgdScript, goal)));
		return SmtUtils.checkSatTerm(script, violated) != LBool.SAT;
	}

	/**
	 * @param context
	 *            K, over the term variables of the program variables
	 * @param goal
	 *            what must hold after the step, over the term variables of the program variables; {@code false} for
	 *            a step into {@link PcTransitionSystem#FINAL}, which must not be taken
	 * @return all abducts, the strongest first; empty if there is no step or no abduct
	 */
	List<Term> abduce(final int fromPc, final int toPc, final Term context, final Term goal) {
		if (!isSupported(goal) || !isSupported(context) || !supports(fromPc, toPc)) {
			throw new IllegalArgumentException("abduction is for integers, reals and bit-vectors only, not for " + goal
					+ " in the context " + context + " after the step from " + fromPc + " to " + toPc);
		}
		final Step step = step(fromPc, toPc);
		if (step == null) {
			return List.of();
		}
		final Script script = mMgdScript.getScript();
		final Term conclusion = SmtUtils.implies(script, step.formula(), step.afterwards(mMgdScript, goal));
		final Set<TermVariable> forbidden = new LinkedHashSet<>(step.post().values());
		forbidden.addAll(step.aux());
		final List<Term> abducts = new ArrayList<>();
		final SubtermPropertyChecker mentionsOld = new SubtermPropertyChecker(step.oldConstants()::contains);
		final IProgressMonitorService monitor = mServices.getProgressMonitorService();
		final IUltimateServiceProvider limited =
				monitor.registerChildTimer(mServices, monitor.getChildTimer(mTimeLimitMillis));
		final List<Term> enumerated;
		try {
			enumerated = new AbductEnumerator(limited, mMgdScript).enumerate(context, conclusion, forbidden);
		} catch (final ToolchainCanceledException e) {
			if (!monitor.continueProcessing()) {
				// Not the time limit of this abduction, but of the whole analysis.
				throw e;
			}
			mTimeouts++;
			return List.of();
		}
		for (final Term abduct : enumerated) {
			// The value of an old variable at the start of a step is no part of the state at a pc value.
			if (!mentionsOld.isSatisfiedBySomeSubterm(abduct)) {
				abducts.add(abduct);
			}
		}
		return abducts;
	}

	/**
	 * The composed step from {@code fromPc} to {@code toPc} over the term variables of the program variables before
	 * it, fresh variables after it for the ones it assigns, and its own auxiliary variables.
	 *
	 * @return null if there is no such step
	 */
	private Step step(final int fromPc, final int toPc) {
		if (!mServices.getProgressMonitorService().continueProcessing()) {
			throw new ToolchainCanceledException(TransitionAbducer.class, "composing a step for abduction");
		}
		final UnmodifiableTransFormula tf = mComposer.between(fromPc, toPc);
		if (tf == null) {
			return null;
		}
		final Map<Term, Term> substitution = new HashMap<>();
		final Set<Term> oldConstants = new HashSet<>();
		for (final Map.Entry<IProgramVar, TermVariable> in : tf.getInVars().entrySet()) {
			final IProgramVar pv = in.getKey();
			if (pv.isOldvar()) {
				substitution.put(in.getValue(), pv.getDefaultConstant());
				oldConstants.add(pv.getDefaultConstant());
			} else {
				substitution.put(in.getValue(), pv.getTermVariable());
			}
		}
		final Map<IProgramVar, TermVariable> post = new HashMap<>();
		for (final IProgramVar pv : PcTransitionSystem.assignedVars(tf)) {
			final TermVariable fresh = mMgdScript.constructFreshTermVariable(POST_NAME, pv.getSort());
			post.put(pv, fresh);
			final TermVariable out = tf.getOutVars().get(pv);
			if (out != null) {
				substitution.put(out, fresh);
			}
		}
		final Term formula = PureSubstitution.apply(mMgdScript, substitution, tf.getFormula());
		return new Step(formula, Collections.unmodifiableMap(post), new ArrayList<>(tf.getAuxVars()), oldConstants);
	}

	/**
	 * @param formula
	 *            the step
	 * @param post
	 *            the fresh variable of each variable the step assigns, for its value afterwards
	 * @param aux
	 *            the auxiliary variables of the step
	 * @param oldConstants
	 *            the constants that stand for old variables at the start of the step
	 */
	private record Step(Term formula, Map<IProgramVar, TermVariable> post, List<TermVariable> aux,
			Set<Term> oldConstants) {
		/** {@code term} over the values after the step: every variable the step assigns is replaced. */
		Term afterwards(final ManagedScript mgdScript, final Term term) {
			final Map<Term, Term> substitution = new HashMap<>();
			for (final Map.Entry<IProgramVar, TermVariable> entry : post.entrySet()) {
				if (!entry.getKey().isOldvar()) {
					substitution.put(entry.getKey().getTermVariable(), entry.getValue());
				}
			}
			return PureSubstitution.apply(mgdScript, substitution, term);
		}
	}
}
