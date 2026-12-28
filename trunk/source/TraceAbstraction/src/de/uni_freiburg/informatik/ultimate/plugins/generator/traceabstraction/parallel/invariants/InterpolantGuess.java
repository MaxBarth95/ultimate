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

import java.util.Map;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * The interpolant sequence of one infeasible trace as the first guess of the invariants, the start of the search of
 * {@link CandidateStrengthener} (where Dillig et al. start with {@code true}). The sequence proves its trace infeasible,
 * so it is the context in which a conjunct of it that is not inductive is strengthened: an abduct must be consistent
 * with it and is simplified against it.
 *
 * @param id
 *            numbers the guesses in the order they arrive
 * @param interpolantAt
 *            for each loop head and waypoint the trace visits, the disjunction of the interpolants of its visits, over
 *            the supplier's script
 *
 * @author Max Barth (max.barth@lmu.de)
 */
record InterpolantGuess(int id, Map<IcfgLocation, Term> interpolantAt) {
	InterpolantGuess {
		interpolantAt = Map.copyOf(interpolantAt);
	}
}
