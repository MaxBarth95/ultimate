/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCfgReader plug-in.
 *
 * The ULTIMATE StrataCfgReader plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCfgReader plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCfgReader plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCfgReader plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCfgReader plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacfg;

import org.junit.Assert;
import org.junit.Test;

import com.google.gson.JsonParser;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests which solver the script of the ICFG gets, depending on the formulas of the file.
 */
public class SolverCommandChoiceTest {

	private static final String QUANTIFIER = "(forall ((x Int)) (= (f x) x))";
	private static final String REGEX = "(str.in_re s (re.* (str.to_re \\\"a\\\")))";

	private static String choose(final String declaration, final String axiom, final String assume,
			final String commandForQuantifiers) {
		final String file = String.format(
				"{\"declarations\":[\"%s\"],\"graphs\":[{\"variables\":[],\"axioms\":[\"%s\"],\"edges\":[{\"assume\":\"%s\"}]}]}",
				declaration, axiom, assume);
		final ILogger logger = UltimateMocks.createUltimateServiceProviderMock(LogLevel.WARN).getLoggingService()
				.getLogger(SolverCommandChoiceTest.class);
		return StrataCfgSource.chooseExternalSolverCommand(
				CfgSmtRegexUsage.of(JsonParser.parseString(file).getAsJsonObject()), "default", "regex",
				commandForQuantifiers, logger);
	}

	@Test
	public void quantifierAnywhere() {
		Assert.assertEquals("quantifiers", choose("", QUANTIFIER, "true", "quantifiers"));
		Assert.assertEquals("quantifiers", choose("", "true", QUANTIFIER, "quantifiers"));
		Assert.assertEquals("quantifiers",
				choose("(define-fun g () Bool (exists ((x Int)) (> x 0)))", "true", "true", "quantifiers"));
	}

	@Test
	public void noQuantifier() {
		Assert.assertEquals("default", choose("", "true", "(= x 1)", "quantifiers"));
		// neither a string nor another symbol is a quantifier
		Assert.assertEquals("default", choose("", "(= s \\\"forall\\\")", "(forall_x |my forall|)", "quantifiers"));
	}

	@Test
	public void emptyCommandIsOff() {
		Assert.assertEquals("default", choose("", QUANTIFIER, "true", ""));
	}

	@Test
	public void regularExpressionsWin() {
		Assert.assertEquals("regex", choose("", QUANTIFIER, REGEX, "quantifiers"));
		// a symbol of sort RegLan rules out the solver for regular expressions
		Assert.assertEquals("quantifiers",
				choose("(declare-const r RegLan)", QUANTIFIER, REGEX, "quantifiers"));
	}
}
