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
import java.util.ArrayList;
import java.util.List;

import de.uni_freiburg.informatik.ultimate.core.lib.results.UnsupportedSyntaxResult;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResultWithSeverity.Severity;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.regressiontest.AbstractRegressionTestSuite;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataCorePreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataCoreSource;
import de.uni_freiburg.informatik.ultimate.test.UltimateRunDefinition;
import de.uni_freiburg.informatik.ultimate.test.decider.ITestResultDecider;
import de.uni_freiburg.informatik.ultimate.test.decider.SafetyCheckTestResultDecider;
import de.uni_freiburg.informatik.ultimate.test.util.TestUtil;

/**
 * Regression tests for Strata Core programs ({@code .core.st}) in {@code examples/programs/regression/strata}. The
 * expected verdict is on the first line of each file ({@code //#Safe}, {@code //#Unsafe}, {@code //#SyntaxError}, or
 * {@code //#Unsupported}: the plugin rejects a construct that Ultimate does not support, with an
 * {@code UnsupportedSyntaxResult}; {@code //#Unknown}: see {@link StrataUnknownDecider}).
 *
 * A file may also state text that Ultimate's results must contain: each line {@code //#Result: text} requires a result
 * whose long description (for a counterexample: the message and the trace) contains {@code text}, and each line
 * {@code //#NotInResult: text} requires that no result's long description contains it. This checks the result messages
 * and the counterexamples in Strata terms.
 *
 * The Strata Core parser needs the external exporter strataToBoogie (trunk/source/StrataToBoogie) on the PATH. Without
 * it, every test is skipped.
 */
public class StrataRegressionTestSuite extends AbstractRegressionTestSuite {

	private static final long DEFAULT_TIMEOUT = 60 * 1000L;
	private static final boolean UNKNOWN_IS_SUCCESS = false;
	private static final String UNSUPPORTED = "#Unsupported";

	private final boolean mExporterFound;

	public StrataRegressionTestSuite() {
		mTimeout = DEFAULT_TIMEOUT;
		mRootFolder = TestUtil.getPathFromTrunk("examples/programs/regression/strata");
		mFiletypesToConsider = new String[] { StrataCoreSource.FILE_ENDING };
		mExporterFound = StrataCoreSource.findExporter(StrataCorePreferenceInitializer.DEF_EXPORTER_PATH) != null;
		if (!mExporterFound) {
			System.err.println(getSkipMessage());
		}
	}

	@Override
	protected ITestResultDecider getTestResultDecider(final UltimateRunDefinition runDefinition) {
		if (!mExporterFound) {
			return new SkipDecider(getSkipMessage());
		}
		if (expectsUnsupported(runDefinition.getInput())) {
			return new ResultTextDecider(new UnsupportedDecider(), runDefinition.getInput());
		}
		if (StrataUnknownDecider.isExpected(runDefinition.getInput())) {
			return new ResultTextDecider(new StrataUnknownDecider(), runDefinition.getInput());
		}
		return new ResultTextDecider(new SafetyCheckTestResultDecider(runDefinition, UNKNOWN_IS_SUCCESS),
				runDefinition.getInput());
	}

	@Override
	protected ITestResultDecider getTestResultDecider(final UltimateRunDefinition runDefinition,
			final String overriddenExpectedVerdict) {
		if (!mExporterFound) {
			return new SkipDecider(getSkipMessage());
		}
		return new ResultTextDecider(
				new SafetyCheckTestResultDecider(runDefinition, UNKNOWN_IS_SUCCESS, overriddenExpectedVerdict),
				runDefinition.getInput());
	}

	private static boolean expectsUnsupported(final File[] inputs) {
		for (final File input : inputs) {
			try {
				final List<String> lines = Files.readAllLines(input.toPath(), StandardCharsets.UTF_8);
				if (!lines.isEmpty() && lines.get(0).contains(UNSUPPORTED)) {
					return true;
				}
			} catch (final IOException e) {
				throw new IllegalStateException("Cannot read " + input, e);
			}
		}
		return false;
	}

	private static String getSkipMessage() {
		return StrataRegressionTestSuite.class.getSimpleName() + ": skipped, because the Strata exporter '"
				+ StrataCorePreferenceInitializer.DEF_EXPORTER_PATH
				+ "' is not on the PATH (build it in trunk/source/StrataToBoogie)";
	}

	/**
	 * Decides like the given decider, and fails a successful test whose results do not contain the text that the
	 * {@code //#Result:} lines of the input file require, or contain the text of a {@code //#NotInResult:} line.
	 */
	private static final class ResultTextDecider implements ITestResultDecider {

		private static final String RESULT = "//#Result:";
		private static final String NOT_IN_RESULT = "//#NotInResult:";

		private final ITestResultDecider mDecider;
		private final List<String> mRequired;
		private final List<String> mForbidden;
		private String mFailure;

		private ResultTextDecider(final ITestResultDecider decider, final File[] inputs) {
			mDecider = decider;
			mRequired = new ArrayList<>();
			mForbidden = new ArrayList<>();
			for (final File input : inputs) {
				try {
					for (final String line : Files.readAllLines(input.toPath(), StandardCharsets.UTF_8)) {
						final String trimmed = line.strip();
						if (trimmed.startsWith(RESULT)) {
							mRequired.add(trimmed.substring(RESULT.length()).strip());
						} else if (trimmed.startsWith(NOT_IN_RESULT)) {
							mForbidden.add(trimmed.substring(NOT_IN_RESULT.length()).strip());
						}
					}
				} catch (final IOException e) {
					throw new IllegalStateException("Cannot read " + input, e);
				}
			}
		}

		@Override
		public TestResult getTestResult(final IUltimateServiceProvider services) {
			final TestResult result = mDecider.getTestResult(services);
			if (result != TestResult.SUCCESS) {
				return result;
			}
			final List<String> texts = new ArrayList<>();
			for (final List<IResult> results : services.getResultService().getResults().values()) {
				for (final IResult r : results) {
					texts.add(r.getLongDescription());
				}
			}
			for (final String required : mRequired) {
				if (texts.stream().noneMatch(t -> t.contains(required))) {
					mFailure = "no result contains \"" + required + "\"";
					return TestResult.FAIL;
				}
			}
			for (final String forbidden : mForbidden) {
				if (texts.stream().anyMatch(t -> t.contains(forbidden))) {
					mFailure = "a result contains \"" + forbidden + "\"";
					return TestResult.FAIL;
				}
			}
			return result;
		}

		@Override
		public TestResult getTestResult(final IUltimateServiceProvider services, final Throwable e) {
			return mDecider.getTestResult(services, e);
		}

		@Override
		public String getResultMessage() {
			return mFailure == null ? mDecider.getResultMessage()
					: mDecider.getResultMessage() + " Result text check failed: " + mFailure;
		}

		@Override
		public String getResultCategory() {
			return mFailure == null ? mDecider.getResultCategory() : "Result text check failed";
		}

		@Override
		public boolean getJUnitSuccess(final TestResult actualResult) {
			return mDecider.getJUnitSuccess(actualResult);
		}
	}

	/**
	 * Succeeds if Ultimate reported an {@link UnsupportedSyntaxResult} and no verdict.
	 */
	private static final class UnsupportedDecider implements ITestResultDecider {

		private String mMessage = "";

		@Override
		public TestResult getTestResult(final IUltimateServiceProvider services) {
			boolean unsupported = false;
			for (final List<IResult> results : services.getResultService().getResults().values()) {
				for (final IResult r : results) {
					if (r instanceof UnsupportedSyntaxResult) {
						unsupported = true;
					} else if (r instanceof IResultWithSeverity
							&& ((IResultWithSeverity) r).getSeverity() == Severity.ERROR) {
						mMessage = "unexpected error result: " + r.getShortDescription();
						return TestResult.FAIL;
					}
				}
			}
			mMessage = unsupported ? "rejected as unsupported, as expected" : "no UnsupportedSyntaxResult";
			return unsupported ? TestResult.SUCCESS : TestResult.FAIL;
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

	/**
	 * Marks a test as skipped, whatever Ultimate reported.
	 */
	private static final class SkipDecider implements ITestResultDecider {

		private final String mMessage;

		private SkipDecider(final String message) {
			mMessage = message;
		}

		@Override
		public TestResult getTestResult(final IUltimateServiceProvider services) {
			return TestResult.IGNORE;
		}

		@Override
		public TestResult getTestResult(final IUltimateServiceProvider services, final Throwable e) {
			return TestResult.IGNORE;
		}

		@Override
		public String getResultMessage() {
			return mMessage;
		}

		@Override
		public String getResultCategory() {
			return "Skipped: Strata exporter not found";
		}

		@Override
		public boolean getJUnitSuccess(final TestResult actualResult) {
			return actualResult == TestResult.SUCCESS;
		}
	}
}
