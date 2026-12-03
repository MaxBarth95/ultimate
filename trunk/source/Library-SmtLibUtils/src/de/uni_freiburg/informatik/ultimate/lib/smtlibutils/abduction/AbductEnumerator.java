/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE SmtLibUtils Library.
 *
 * The ULTIMATE SmtLibUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SmtLibUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SmtLibUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SmtLibUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SmtLibUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.abduction;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.function.ToIntFunction;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.CommuhashNormalFormTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.PartialQuantifierElimination;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.QuantifierUtils;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Enumerates several solutions of an abduction problem, the strongest first: for a premise χ and a conclusion γ such
 * that χ ⇒ γ is not valid, formulas ψ with {@code χ ∧ ψ ⊨ γ} and {@code χ ∧ ψ} satisfiable, over the free variables of χ
 * and γ except the forbidden ones.
 * <p>
 * The algorithm of Dillig, Dillig, Li and McMillan, "Inductive Invariant Generation via Abductive Inference" (OOPSLA
 * 2013, Fig. 4): with φ = ∀forbidden. (χ ⇒ γ), each solution is ∀V. φ for a maximum universal subset V of φ that is
 * consistent with χ and the negations of the solutions before ({@link MaximumUniversalSetComputation}), simplified with
 * χ as context. A larger V leaves fewer variables, so the first solution is the one over the fewest variables, and every
 * next one is consistent with the negation of the ones before, so they differ.
 * <p>
 * In contrast to {@link Abducer}, which computes one solution, this returns no solution instead of a quantified
 * formula if a quantifier cannot be eliminated, and caps the branch and bound of the maximum universal subset, which is
 * exponential in the number of variables.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class AbductEnumerator {

	/** Above this many free variables, the maximum universal subset is not computed, see {@link #enumerate}. */
	public static final int DEFAULT_MAX_MUS_VARIABLES = 8;

	private static final SimplificationTechnique SIMPLIFICATION_TECHNIQUE = SimplificationTechnique.SIMPLIFY_DDA;

	private final IUltimateServiceProvider mServices;
	private final ManagedScript mMgdScript;
	private final ToIntFunction<TermVariable> mCost;
	private final int mMaxMusVariables;

	/**
	 * @param services
	 *            used for quantifier elimination and simplification; its progress monitor ends the enumeration
	 * @param mgdScript
	 *            the script of all terms, used for satisfiability checks. Must not be locked by anyone else, since
	 *            quantifier elimination may take the lock.
	 * @param cost
	 *            the cost of a variable; the maximum universal subset maximizes the cost it eliminates, so the
	 *            solutions keep the cheap variables
	 * @param maxMusVariables
	 *            if φ has more free variables, the only solution is φ itself, simplified
	 */
	public AbductEnumerator(final IUltimateServiceProvider services, final ManagedScript mgdScript,
			final ToIntFunction<TermVariable> cost, final int maxMusVariables) {
		mServices = services;
		mMgdScript = mgdScript;
		mCost = cost;
		mMaxMusVariables = maxMusVariables;
	}

	public AbductEnumerator(final IUltimateServiceProvider services, final ManagedScript mgdScript) {
		this(services, mgdScript, x -> 1, DEFAULT_MAX_MUS_VARIABLES);
	}

	/**
	 * @param premise
	 *            χ
	 * @param conclusion
	 *            γ
	 * @param forbidden
	 *            variables that no solution may mention, e.g. the variables after a transition
	 * @param max
	 *            at most this many solutions
	 * @return solutions, the strongest first, without duplicates. Empty if there is none, if a quantifier could not be
	 *         eliminated, or if the solver could not decide the consistency of one.
	 * @throws ToolchainCanceledException
	 *             if the progress monitor of the services says stop
	 */
	public List<Term> enumerate(final Term premise, final Term conclusion, final Set<TermVariable> forbidden,
			final int max) {
		final Script script = mMgdScript.getScript();
		final List<Term> result = new ArrayList<>();
		if (max <= 0) {
			return result;
		}
		final Term phi = eliminate(SmtUtils.quantifier(script, QuantifiedFormula.FORALL, forbidden,
				SmtUtils.implies(script, premise, conclusion)));
		if (!QuantifierUtils.isQuantifierFree(phi)) {
			return result;
		}
		Term context = premise;
		while (result.size() < max) {
			checkCanceled();
			if (SmtUtils.checkSatTerm(script, SmtUtils.and(script, context, phi)) != LBool.SAT) {
				break;
			}
			final Term universal;
			final boolean weakest;
			if (phi.getFreeVars().length > mMaxMusVariables) {
				universal = phi;
				weakest = true;
			} else {
				final MaximumUniversalSetComputation mus =
						new MaximumUniversalSetComputation(mServices, mMgdScript, phi, context, mCost);
				universal = mus.getQuantifiedFormula();
				// Nothing is eliminated: this is phi itself, and there is no weaker solution.
				weakest = mus.getVariables().isEmpty();
			}
			if (!QuantifierUtils.isQuantifierFree(universal)) {
				break;
			}
			final Term solution = SmtUtils.simplify(mMgdScript, universal, premise, mServices, SIMPLIFICATION_TECHNIQUE);
			assert isSolution(premise, conclusion, solution) : "abduction failed: " + premise + " and " + solution
					+ " do not imply " + conclusion + ", or are inconsistent";
			if (result.contains(solution)) {
				break;
			}
			result.add(solution);
			if (weakest) {
				break;
			}
			context = SmtUtils.and(script, context, SmtUtils.not(script, solution));
		}
		return result;
	}

	private Term eliminate(final Term quantified) {
		final Term normalized = CommuhashNormalFormTransformer.apply(mMgdScript.getScript(), quantified);
		return PartialQuantifierElimination.eliminate(mServices, mMgdScript, normalized, SIMPLIFICATION_TECHNIQUE);
	}

	private void checkCanceled() {
		if (!mServices.getProgressMonitorService().continueProcessing()) {
			throw new ToolchainCanceledException(AbductEnumerator.class, "enumerating solutions of abduction");
		}
	}

	/** Sufficient and consistent; an answer the solver cannot decide counts as fine. */
	private boolean isSolution(final Term premise, final Term conclusion, final Term solution) {
		final Script script = mMgdScript.getScript();
		final LBool sufficient = SmtUtils.checkSatTerm(script,
				SmtUtils.and(script, premise, solution, SmtUtils.not(script, conclusion)));
		final LBool consistent = SmtUtils.checkSatTerm(script, SmtUtils.and(script, premise, solution));
		return sufficient != LBool.SAT && consistent != LBool.UNSAT;
	}
}
