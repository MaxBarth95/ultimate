/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils;

import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.interpolant.TracePredicates;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicateUnifier;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.IncrementalPlicationChecker.Validity;


/**
 * {@link CoverageAnalysis} that also counts, per program point that occurs more than once, how the pairs of its
 * occurrences are covered. Used to grade imperfect interpolant sequences: a sequence can close one loop and leave another
 * open, which "perfect yes/no" does not show.
 */
public class LoopCoverageAnalysis<CL> extends CoverageAnalysis<CL> {

	/** Counts of the pairs (earlier, later occurrence) of one program point. */
	public static final class LocationCoverage {
		private int mPairs;
		private int mTrivial;
		private int mTrivialTrue;
		private int mCovered;
		private int mRefuted;
		private int mUnknown;

		public int getPairs() {
			return mPairs;
		}

		/** Pairs with the same predicate at both occurrences. */
		public int getTrivial() {
			return mTrivial;
		}

		/** Trivial pairs where that predicate is true. */
		public int getTrivialTrue() {
			return mTrivialTrue;
		}

		/** Non-trivial pairs where the later predicate implies the earlier one. */
		public int getCovered() {
			return mCovered;
		}

		/** Non-trivial pairs where it does not. */
		public int getRefuted() {
			return mRefuted;
		}

		/** Non-trivial pairs that the solver could not decide or that were not checked. */
		public int getUnknown() {
			return mUnknown;
		}

		/**
		 * @return closed (every pair covered, not all of them by the predicate true), vacuous (every pair trivially
		 *         covered by true), partial (some non-trivial pairs covered, some not), open (no non-trivial pair
		 *         covered)
		 */
		public String getClassification() {
			if (mRefuted == 0 && mUnknown == 0) {
				return mTrivialTrue == mPairs ? "vacuous" : "closed";
			}
			return mCovered > 0 ? "partial" : "open";
		}
	}

	private final Map<CL, LocationCoverage> mCoverage = new LinkedHashMap<>();

	public LoopCoverageAnalysis(final IUltimateServiceProvider services, final TracePredicates ipp,
			final List<CL> programPointSequence, final ILogger logger, final IPredicateUnifier predicateUnifier) {
		super(services, ipp, programPointSequence, logger, predicateUnifier);
	}

	private LocationCoverage of(final int position) {
		return mCoverage.computeIfAbsent(getProgramPoint(position), x -> new LocationCoverage());
	}

	@Override
	protected void processTrivialCovering(final int currentPosition, final int previousOccurrence) {
		final LocationCoverage c = of(currentPosition);
		c.mPairs++;
		c.mTrivial++;
		if (SmtUtils.isTrueLiteral(mIpp.getPredicate(currentPosition).getFormula())) {
			c.mTrivialTrue++;
		}
	}

	@Override
	protected void processCoveringResult(final int currentPosition, final int previousOccurrence,
			final Validity lbool) {
		final LocationCoverage c = of(currentPosition);
		c.mPairs++;
		switch (lbool) {
		case VALID -> c.mCovered++;
		case INVALID -> c.mRefuted++;
		default -> c.mUnknown++;
		}
	}

	/** @return per repeated program point (by its string representation), in order of first occurrence */
	public Map<String, LocationCoverage> getLocationCoverage() {
		final Map<String, LocationCoverage> result = new LinkedHashMap<>();
		mCoverage.forEach((pp, c) -> result.put(String.valueOf(pp), c));
		return Collections.unmodifiableMap(result);
	}
}
