/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE UnitTest Library.
 *
 * The ULTIMATE UnitTest Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE UnitTest Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE UnitTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE UnitTest Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE UnitTest Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimatetest.results;

import java.util.Arrays;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.UnaryOperator;

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.lib.results.AllSpecificationsHoldResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.ResultSummarizer;
import de.uni_freiburg.informatik.ultimate.core.lib.results.ResultSummarizer.ToolchainResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.ViolationOfUnknownCheckResult;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.services.IResultService;
import de.uni_freiburg.informatik.ultimate.test.decider.overallresult.SafetyCheckerOverallResult;
import de.uni_freiburg.informatik.ultimate.test.decider.overallresult.SafetyCheckerOverallResultEvaluator;

/**
 * @author Max Barth (max.barth@lmu.de)
 */
public class ViolationOfUnknownCheckResultTest {
	private static final String PLUGIN = "plugin";

	private static ViolationOfUnknownCheckResult result(final Check... checks) {
		return new ViolationOfUnknownCheckResult(PLUGIN, Arrays.asList(checks));
	}

	@Test
	public void programIsIncorrect() {
		final AllSpecificationsHoldResult other = new AllSpecificationsHoldResult(PLUGIN, "");
		final ViolationOfUnknownCheckResult violation = result(new Check(Spec.ASSERT), new Check(Spec.ASSERT));
		Assert.assertEquals(ToolchainResult.INCORRECT,
				new ResultSummarizer(Map.of(PLUGIN, List.of(violation))).getResultSummary());
		Assert.assertEquals(ToolchainResult.INCORRECT,
				new ResultSummarizer(Map.of(PLUGIN, List.of(other, violation))).getResultSummary());
	}

	@Test
	public void testSuitesSeeAnUnsafeProgram() {
		Assert.assertEquals(SafetyCheckerOverallResult.UNSAFE, overallResult(result(new Check(Spec.ASSERT))));
		Assert.assertEquals(SafetyCheckerOverallResult.UNSAFE_FREE,
				overallResult(result(new Check(Spec.MEMORY_FREE), new Check(Spec.MEMORY_FREE))));
		Assert.assertEquals(SafetyCheckerOverallResult.UNSAFE,
				overallResult(result(new Check(Spec.MEMORY_FREE), new Check(Spec.MEMORY_DEREFERENCE))));
	}

	private static SafetyCheckerOverallResult overallResult(final ViolationOfUnknownCheckResult result) {
		final SafetyCheckerOverallResultEvaluator evaluator = new SafetyCheckerOverallResultEvaluator();
		evaluator.evaluateOverallResult(new IResultService() {
			@Override
			public Map<String, List<IResult>> getResults() {
				return Map.of(PLUGIN, List.of(result));
			}

			@Override
			public void reportResult(final String pluginId, final IResult reported) {
				throw new UnsupportedOperationException();
			}

			@Override
			public void registerTransformer(final String name, final UnaryOperator<IResult> resultTransformer) {
				throw new UnsupportedOperationException();
			}
		});
		return evaluator.getOverallResult();
	}

	@Test
	public void commonKindIsNamed() {
		final ViolationOfUnknownCheckResult result =
				result(new Check(Spec.INTEGER_OVERFLOW), new Check(Spec.INTEGER_OVERFLOW));
		Assert.assertEquals(Set.of(Spec.INTEGER_OVERFLOW), result.getCommonSpec());
		Assert.assertTrue(result.getShortDescription().contains(Spec.INTEGER_OVERFLOW.getDefaultNegativeMessage()));
		Assert.assertTrue(result.getShortDescription().contains("not known which of the 2 checks"));
	}

	@Test
	public void differentKindsAreNotNamed() {
		for (final ViolationOfUnknownCheckResult result : List.of(
				result(new Check(Spec.INTEGER_OVERFLOW), new Check(Spec.ASSERT)),
				result(new Check(Spec.INTEGER_OVERFLOW), null))) {
			Assert.assertEquals(Set.of(), result.getCommonSpec());
			Assert.assertEquals("some check is violated, but it is not known which of the 2 checks",
					result.getShortDescription());
		}
	}

	@Test
	public void needsACheck() {
		Assert.assertThrows(IllegalArgumentException.class, ViolationOfUnknownCheckResultTest::result);
	}
}
