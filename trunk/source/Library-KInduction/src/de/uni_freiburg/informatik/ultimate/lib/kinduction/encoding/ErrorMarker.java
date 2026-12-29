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
package de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.UnaryOperator;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Lets the model of a satisfiable base case say which error state it reaches. {@link PcTransitionSystem#FINAL} stands
 * for all error states at once, so the pc does not tell. Hence every path of the last step that ends in the error state
 * number {@code i} also says {@code marker = i}, see {@link #baseCondition}, where {@code marker} is one constant. In a
 * model of the base case, the path that holds therefore ends in the error state whose number is the value of
 * {@code marker}, and every query with these equations is satisfiable iff it is without them.
 * <p>
 * The value of the marker is a number, which a solver can always print. The value of a formula on the path need not be:
 * with quantifiers, z3 may answer with a quantified formula.
 * <p>
 * Without a choice, i.e. with one error state, there is no marker, and the queries are those without it.
 * <p>
 * An error state can be left out ({@link #leaveOut}), then no step ends there any more.
 *
 * @param <NODE>
 *            state type of the transition system
 * @param <STATE>
 *            what an error state is; several nodes may be the same one, e.g. in several copies of a procedure
 * @author Max Barth (max.barth@lmu.de)
 */
public final class ErrorMarker<NODE, STATE> {

	private final Script mScript;
	private final Function<NODE, STATE> mStateOfNode;
	/** Every error state, by its number. */
	private final List<STATE> mStates;
	private final Map<STATE, Term> mConditions = new LinkedHashMap<>();
	private final Set<STATE> mLeftOut = new LinkedHashSet<>();
	private final CounterSort mSort;
	/** Null if there is no choice. */
	private final Term mMarker;

	/**
	 * Declares the marker, so it must not be called inside the {@code push} of a query.
	 *
	 * @param lock
	 *            the owner of {@code mgdScript}'s lock
	 * @param name
	 *            the name of the marker
	 * @param errorNodes
	 *            the nodes in which a step to {@link PcTransitionSystem#FINAL} can end
	 */
	public ErrorMarker(final ManagedScript mgdScript, final Object lock, final String name,
			final CounterSort counterSort, final Collection<NODE> errorNodes,
			final Function<NODE, STATE> stateOfNode) {
		mScript = mgdScript.getScript();
		mStateOfNode = stateOfNode;
		final Set<STATE> states = new LinkedHashSet<>();
		errorNodes.forEach(node -> states.add(stateOfNode.apply(node)));
		mStates = new ArrayList<>(states);
		if (mStates.size() < 2) {
			mSort = null;
			mMarker = null;
			return;
		}
		mSort = counterSort.narrowedTo(mScript, mStates.size() - 1);
		mgdScript.declareFun(lock, name, new Sort[0], mSort.getSort());
		mMarker = mScript.term(name);
		for (int i = 0; i < mStates.size(); i++) {
			mConditions.put(mStates.get(i), SmtUtils.binaryEquality(mScript, mMarker, mSort.value(mScript, i)));
		}
	}

	/** @return whether the marker decides between several error states, so that the base case has to mention it */
	public boolean isNeeded() {
		return mStates.size() - mLeftOut.size() > 1;
	}

	/** @return what a path of the base case that ends in {@code node} has to satisfy, false if none may end there */
	public Term baseCondition(final NODE node) {
		return isNeeded() && !isLeftOut(node) ? mConditions.get(mStateOfNode.apply(node)) : stepCondition(node);
	}

	/** @return true if a path of the step case may end in {@code node}, false if not */
	public Term stepCondition(final NODE node) {
		return mScript.term(isLeftOut(node) ? "false" : "true");
	}

	private boolean isLeftOut(final NODE node) {
		return mLeftOut.contains(mStateOfNode.apply(node));
	}

	/** From now on, no step ends in {@code state}. The steps built before have to be built again. */
	public void leaveOut(final STATE state) {
		if (!mStates.contains(state) || !mLeftOut.add(state)) {
			throw new IllegalArgumentException(state + " is no error state that is left");
		}
	}

	/** @return the error states left out so far */
	public Set<STATE> getLeftOut() {
		return Collections.unmodifiableSet(mLeftOut);
	}

	/** @return the error states that are not left out */
	public Set<STATE> getRemaining() {
		final Set<STATE> result = new LinkedHashSet<>(mStates);
		result.removeAll(mLeftOut);
		return result;
	}

	/**
	 * @param valueInModel
	 *            the value of a constant in the model of a base case with {@link #baseCondition}
	 * @return the error state this model reaches
	 */
	public STATE read(final UnaryOperator<Term> valueInModel) {
		final Set<STATE> remaining = getRemaining();
		if (remaining.isEmpty()) {
			throw new AssertionError("the base case is satisfiable, but there is no error state it could reach");
		}
		if (!isNeeded()) {
			return remaining.iterator().next();
		}
		final int number = mSort.toInt(valueInModel.apply(mMarker), "the error state");
		if (number < 0 || number >= mStates.size() || !remaining.contains(mStates.get(number))) {
			throw new AssertionError("the k-induction model reaches the error state number " + number
					+ ", but there are only " + remaining + " of " + mStates);
		}
		return mStates.get(number);
	}
}
