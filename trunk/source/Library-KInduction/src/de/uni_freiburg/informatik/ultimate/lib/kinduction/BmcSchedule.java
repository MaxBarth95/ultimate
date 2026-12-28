/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE KInduction Library.
 *
 * The ULTIMATE KInduction Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE KInduction Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE KInduction Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE KInduction Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE KInduction Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.kinduction;

/**
 * Up to which {@code k} {@link KInduction} asks the step case. After that it only does bounded model checking: base case
 * and forward condition, one more step at a time. Step cases of a large {@code k} are expensive and rarely unsat, while
 * the queries from INIT stay cheap; with a transition system that shrinks (see {@link ILiveAbstraction}), the
 * forward condition proves a program as soon as what is left of it is bounded.
 * <p>
 * In bounded model checking, a shrink keeps the steps already in the solver and builds only the new ones on the smaller
 * system. Every step of such a mixed unrolling is a step of the whole system, so a satisfiable base case is a violation.
 * Every feasible error path takes only edges that are left at every step, so it is a path of every mixed unrolling: the
 * base cases still find it, and the forward condition of {@code k} is still satisfied by its first {@code k} steps if it
 * is longer. So an unsat forward condition after unsat base cases still proves the program.
 * <p>
 * Invariants of the invariant supplier hold in every reachable state, which is every state of a run from INIT, so they
 * change no answer of a base case or a forward condition: k-induction stops taking them, see
 * {@link IInvariantSupplier#stepCasesOver()}.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class BmcSchedule {

	private static final BmcSchedule NEVER = new BmcSchedule(0);

	private final int mLastStepCaseK;

	/**
	 * @param lastStepCaseK
	 *            the last {@code k} with a step case, {@code 0} for a step case at every {@code k}
	 */
	public BmcSchedule(final int lastStepCaseK) {
		if (lastStepCaseK < 0) {
			throw new IllegalArgumentException(
					"The last k with a step case must not be negative, but is " + lastStepCaseK);
		}
		mLastStepCaseK = lastStepCaseK;
	}

	/** @return a schedule with a step case at every {@code k}, i.e. plain k-induction */
	public static BmcSchedule never() {
		return NEVER;
	}

	/** @return whether {@code k} is asked by bounded model checking only, without a step case */
	public boolean isBmc(final int k) {
		return mLastStepCaseK > 0 && k > mLastStepCaseK;
	}

	/** @return whether {@code k} is the first {@code k} without a step case */
	public boolean startsAt(final int k) {
		return mLastStepCaseK > 0 && k == mLastStepCaseK + 1;
	}

	/** @return the last {@code k} with a step case, {@code 0} if every {@code k} has one */
	public int getLastStepCaseK() {
		return mLastStepCaseK;
	}
}
