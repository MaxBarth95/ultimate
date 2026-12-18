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

import java.util.Set;

/**
 * Where k-induction learns, while it runs, which letters of its abstraction can still be on a feasible error path, so
 * that it can drop the rest of its transition system, see {@link TransitionSystemShrinker}. Trace abstraction is such
 * a source: every feasible error path stays in its refined abstraction, so the letters some transition of it still uses
 * include every letter of every feasible error path.
 * <p>
 * Called by the k-induction thread, possibly while another thread publishes a new set: an implementation has to be
 * thread-safe.
 *
 * @param <LETTER>
 *            the letters of k-induction's abstraction
 * @author Max Barth (max.barth@lmu.de)
 */
public interface ILiveLetters<LETTER> {

	/**
	 * A set of letters that contains every letter of every feasible error path of the program.
	 *
	 * @param version
	 *            increases with every new set, so that k-induction only looks at a set once
	 * @param letters
	 *            the letters, of k-induction's abstraction; must not change any more
	 */
	record LiveLetters<LETTER>(int version, Set<LETTER> letters) {
	}

	/**
	 * Never waits.
	 *
	 * @return the latest set, or {@code null} if there is none yet
	 */
	LiveLetters<LETTER> latest();
}
