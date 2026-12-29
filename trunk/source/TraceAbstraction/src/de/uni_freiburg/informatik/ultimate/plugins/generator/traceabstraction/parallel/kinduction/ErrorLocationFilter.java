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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.kinduction;

import java.util.Collections;
import java.util.EnumSet;
import java.util.Map.Entry;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.lib.results.UnprovabilityReason;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.IErrorStateFilter;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.KInduction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.AbstractCegarLoop.CegarLoopResultBuilder;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.AbstractCegarLoop.Result;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * Tells {@link KInduction} by the {@link Check} of an error location whether it is a violation to reach it, and
 * registers those that are none and were found to be reachable.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class ErrorLocationFilter implements IErrorStateFilter<IPredicate> {

	/** The specifications whose locations may, or should, be reachable. */
	private static final Set<Spec> NO_VIOLATION = EnumSet.noneOf(Spec.class);

	private final CegarLoopResultBuilder mResultBuilder;
	private final UnprovabilityReason mOverapproximation;
	private final Set<IcfgLocation> mReached = ConcurrentHashMap.newKeySet();

	/**
	 * @param overapproximations
	 *            what the letters of the abstraction overapproximate, see
	 *            {@link KInductionWorkerThread#overapproximations}. If there is anything, a model of k-induction may be
	 *            spurious, so a location it reaches is UNKNOWN.
	 */
	public ErrorLocationFilter(final CegarLoopResultBuilder resultBuilder,
			final HashRelation<String, ILocation> overapproximations) {
		mResultBuilder = resultBuilder;
		mOverapproximation = overapproximations.isEmpty() ? null : reason(overapproximations);
	}

	private static UnprovabilityReason reason(final HashRelation<String, ILocation> overapproximations) {
		final Entry<String, ILocation> first = overapproximations.iterator().next();
		return new UnprovabilityReason("overapproximation of " + first.getKey(), first.getValue());
	}

	@Override
	public boolean isViolation(final IPredicate state) {
		final Check check = Check.getAnnotation(KInductionWorkerThread.programPoint(state));
		return check == null || Collections.disjoint(check.getSpec(), NO_VIOLATION);
	}

	/** Several states can have the same location, then only the first one is registered. */
	@Override
	public void reached(final IPredicate state) {
		final IcfgLocation location = KInductionWorkerThread.programPoint(state);
		if (!mReached.add(location)) {
			return;
		}
		if (mOverapproximation != null) {
			mResultBuilder.addResult(location, Result.UNKNOWN, null, null, mOverapproximation);
		} else {
			// UNSAFE only says that the location is reachable, the result reporter knows what this means for it.
			mResultBuilder.addResult(location, Result.UNSAFE, KInductionWorkerThread.emptyExecution(), null, null);
		}
	}

	/** @return the locations the model of k-induction reaches, which are no violations and have a result by now */
	public Set<IcfgLocation> getReached() {
		return Collections.unmodifiableSet(mReached);
	}
}
