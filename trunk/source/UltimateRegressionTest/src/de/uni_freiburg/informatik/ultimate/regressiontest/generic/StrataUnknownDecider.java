/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Regression Test Library.
 *
 * The ULTIMATE Regression Test Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Regression Test Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Regression Test Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Regression Test Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Regression Test Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.regressiontest.generic;

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.core.lib.results.CounterExampleResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.UnprovableResult;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity.Severity;
import de.uni_freiburg.informatik.ultimate.core.model.results.ITimeoutResult;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.test.decider.ITestResultDecider;

/**
 * For Strata programs whose first line says {@code //#Unknown}: succeeds if Ultimate reported an
 * {@link UnprovableResult} (e.g. a counterexample through an overapproximation) and neither a counterexample nor an
 * error. A timeout is not the expected unknown. Used for programs on which a sound overapproximation must not give a
 * verdict, e.g. a loop cut at a too weak invariant (docs/strata-frontend/LOOP-INVARIANTS.md).
 */
final class StrataUnknownDecider implements ITestResultDecider {

	private static final String UNKNOWN = "#Unknown";

	private String mMessage = "";

	static boolean isExpected(final File[] inputs) {
		for (final File input : inputs) {
			try {
				final List<String> lines = Files.readAllLines(input.toPath(), StandardCharsets.UTF_8);
				if (!lines.isEmpty() && lines.get(0).contains(UNKNOWN)) {
					return true;
				}
			} catch (final IOException e) {
				throw new IllegalStateException("Cannot read " + input, e);
			}
		}
		return false;
	}

	@Override
	public TestResult getTestResult(final IUltimateServiceProvider services) {
		boolean unprovable = false;
		for (final List<IResult> results : services.getResultService().getResults().values()) {
			for (final IResult r : results) {
				if (r instanceof CounterExampleResult) {
					mMessage = "unexpected counterexample: " + r.getShortDescription();
					return TestResult.FAIL;
				}
				if (r instanceof ITimeoutResult) {
					mMessage = "timeout: " + r.getShortDescription();
					return TestResult.FAIL;
				}
				if (r instanceof UnprovableResult) {
					unprovable = true;
				} else if (r instanceof IResultWithSeverity
						&& ((IResultWithSeverity) r).getSeverity() == Severity.ERROR) {
					mMessage = "unexpected error result: " + r.getShortDescription();
					return TestResult.FAIL;
				}
			}
		}
		mMessage = unprovable ? "unknown (unprovable), as expected" : "no UnprovableResult";
		return unprovable ? TestResult.SUCCESS : TestResult.FAIL;
	}

	@Override
	public TestResult getTestResult(final IUltimateServiceProvider services, final Throwable e) {
		mMessage = "exception: " + e;
		return TestResult.FAIL;
	}

	@Override
	public String getResultMessage() {
		return mMessage;
	}

	@Override
	public String getResultCategory() {
		return mMessage;
	}

	@Override
	public boolean getJUnitSuccess(final TestResult actualResult) {
		return actualResult == TestResult.SUCCESS;
	}
}
