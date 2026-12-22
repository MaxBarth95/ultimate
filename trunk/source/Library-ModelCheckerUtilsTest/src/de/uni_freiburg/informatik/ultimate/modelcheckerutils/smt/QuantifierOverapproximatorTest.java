/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtilsTest Library.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtilsTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtilsTest Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtilsTest Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.modelcheckerutils.smt;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.CommuhashNormalFormTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.PartialQuantifierElimination;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.QuantifierOverapproximator;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * {@link QuantifierOverapproximator} works on the Boolean structure of an NNF formula and takes a literal as a whole.
 * A Bool argument of a function inside an atom is not part of that structure: it need not be in NNF (Strata-Python's
 * {@code from_bool(not(...))} made the transformer throw "NNF required for sound overapproximation"), and a
 * quantified formula there has no polarity (replacing it by true was not an overapproximation).
 */
public class QuantifierOverapproximatorTest {

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mScript = UltimateMocks.createZ3Script(LogLevel.INFO);
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		new FunDecl(SmtSortUtils::getIntSort, "x", "y").declareFuns(mScript);
		new FunDecl(SmtSortUtils::getBoolSort, "a", "b", "c").declareFuns(mScript);
		new FunDecl(new FunDecl.SortConstructor[] { SmtSortUtils::getBoolSort }, SmtSortUtils::getIntSort, "f")
				.declareFuns(mScript);
		new FunDecl(new FunDecl.SortConstructor[] { SmtSortUtils::getIntSort }, SmtSortUtils::getBoolSort, "p")
				.declareFuns(mScript);
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	private Term parse(final String term) {
		return CommuhashNormalFormTransformer.apply(mScript, TermParseUtils.parseTerm(mScript, term));
	}

	/**
	 * A Bool argument that is not in NNF, inside a literal without quantifiers: the literal stays as it is.
	 */
	@Test
	public void boolArgumentNotInNnf() {
		final Term input = parse("(and (or c (= (f (not (and a b))) y)) (forall ((z Int)) (p z)))");
		final Term expected = parse("(or c (= (f (not (and a b))) y))");
		Assert.assertEquals(expected, QuantifierOverapproximator.apply(mScript, input));
	}

	/**
	 * A quantified formula inside an atom: the literal is replaced as a whole. Replacing the quantified formula alone,
	 * {@code (= (f true) y)}, would not be implied by the input.
	 */
	@Test
	public void quantifierInsideAtom() {
		final Term input = parse("(and c (= (f (forall ((z Int)) (p z))) y))");
		Assert.assertEquals(parse("c"), QuantifierOverapproximator.apply(mScript, input));
	}

	/**
	 * A negated atom with a quantified formula inside is a literal too.
	 */
	@Test
	public void quantifierInsideNegatedAtom() {
		final Term input = parse("(or c (not (= (f (exists ((z Int)) (p z))) x)))");
		Assert.assertEquals(parse("true"), QuantifierOverapproximator.apply(mScript, input));
	}

	/**
	 * Quantifier elimination as the strongest postcondition calls it: the context of the quantified conjunct is its
	 * sibling, which has a Bool argument that is not in NNF. This threw "NNF required for sound overapproximation".
	 */
	@Test
	public void eliminateLightWithBoolArgument() {
		final Term input = parse("(and (or c (= (f (not (and a b))) y)) (exists ((v Int)) (and (= v y) (p v))))");
		final Term result = PartialQuantifierElimination.eliminateLight(mServices, mMgdScript, input);
		Assert.assertEquals(parse("(and (or c (= (f (not (and a b))) y)) (p y))"), result);
	}
}
