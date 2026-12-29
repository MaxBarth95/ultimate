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
 * Tells {@link KInduction} which error states are no violation of the specification. The abstraction has one kind of
 * accepting state only, but not everything whose reachability is asked for is bad: a cover location, say, is expected
 * to be reachable.
 * <p>
 * If k-induction finds that such a state is reachable, it says so by {@link #reached}, leaves the state out of its
 * queries, and goes on with the others.
 *
 * @param <STATE>
 *            state type of the abstraction
 * @author Max Barth (max.barth@lmu.de)
 */
public interface IErrorStateFilter<STATE> {

	/** @return whether the program is incorrect if the error state {@code state} is reachable */
	boolean isViolation(STATE state);

	/** An error state that is no violation was found to be reachable. Called at most once for each. */
	void reached(STATE state);

	/** @return the filter for which every error state is a violation */
	static <STATE> IErrorStateFilter<STATE> allAreViolations() {
		return new IErrorStateFilter<>() {
			@Override
			public boolean isViolation(final STATE state) {
				return true;
			}

			@Override
			public void reached(final STATE state) {
				throw new AssertionError(state + " is a violation");
			}
		};
	}
}
