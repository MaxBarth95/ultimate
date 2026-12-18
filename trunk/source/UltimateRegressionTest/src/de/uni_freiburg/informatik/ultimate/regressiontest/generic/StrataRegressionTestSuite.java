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
 * expected verdict is on the first line of each file ({@code //#Safe}, {@code //#Unsafe}, {@code //#SyntaxError}).
 *
 * The Strata Core parser needs the external exporter strataToBoogie (trunk/source/StrataToBoogie) on the PATH. Without
 * it, every test is skipped.
 */
public class StrataRegressionTestSuite extends AbstractRegressionTestSuite {

	/**
	 * Recursive functions become quantified definitional axioms, for which z3 often cannot find models, so some queries
	 * run to the solver timeout. The rec-function tests (s39c, s39d) need up to about 140 s.
	 */
	private static final long DEFAULT_TIMEOUT = 240 * 1000L;
	private static final boolean UNKNOWN_IS_SUCCESS = false;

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
		return new SafetyCheckTestResultDecider(runDefinition, UNKNOWN_IS_SUCCESS);
	}

	@Override
	protected ITestResultDecider getTestResultDecider(final UltimateRunDefinition runDefinition,
			final String overriddenExpectedVerdict) {
		if (!mExporterFound) {
			return new SkipDecider(getSkipMessage());
		}
		return new SafetyCheckTestResultDecider(runDefinition, UNKNOWN_IS_SUCCESS, overriddenExpectedVerdict);
	}

	private static String getSkipMessage() {
		return StrataRegressionTestSuite.class.getSimpleName() + ": skipped, because the Strata exporter '"
				+ StrataCorePreferenceInitializer.DEF_EXPORTER_PATH
				+ "' is not on the PATH (build it in trunk/source/StrataToBoogie)";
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
