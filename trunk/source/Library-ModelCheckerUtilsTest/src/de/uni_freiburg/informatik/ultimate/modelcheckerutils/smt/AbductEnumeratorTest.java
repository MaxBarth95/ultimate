/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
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

import java.util.List;
import java.util.Set;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.CommuhashNormalFormTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.abduction.AbductEnumerator;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests {@link AbductEnumerator}.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public class AbductEnumeratorTest {
	private static final long TEST_TIMEOUT_MILLISECONDS = 10_000;
	private static final LogLevel LOG_LEVEL = LogLevel.INFO;
	private static final String SOLVER_COMMAND = "z3 SMTLIB2_COMPLIANT=true -t:1000 -memory:2024 -smt2 -in";

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LOG_LEVEL);
		mServices.getProgressMonitorService().setDeadline(System.currentTimeMillis() + TEST_TIMEOUT_MILLISECONDS);
		mScript = new HistoryRecordingScript(UltimateMocks.createSolver(SOLVER_COMMAND, LOG_LEVEL));
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	/** The example of Dillig et al. (OOPSLA 2013): eliminating n from x >= n ==> y >= n gives the invariant y >= x. */
	@Test
	public void holaExample() {
		final Term premise = parse("(>= x n)", "(x Int)", "(n Int)");
		final Term conclusion = parse("(>= y n)", "(y Int)", "(n Int)");
		final List<Term> result = new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion,
				Set.of(variable("n")));
		Assert.assertEquals(1, result.size());
		assertEquivalent(parse("true"), parse("(>= y x)", "(x Int)", "(y Int)"), result.get(0));
	}

	/** The precondition of a transition: x1 is the value after it, so it is forbidden. */
	@Test
	public void transitionPrecondition() {
		final Term premise = parse("(= x1 (+ x0 y0))", "(x0 Int)", "(y0 Int)", "(x1 Int)");
		final Term conclusion = parse("(>= x1 0)", "(x1 Int)");
		final List<Term> result = new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion,
				Set.of(variable("x1")));
		Assert.assertFalse(result.isEmpty());
		assertEquivalent(parse("true"), parse("(>= (+ x0 y0) 0)", "(x0 Int)", "(y0 Int)"), result.get(0));
	}

	/** First the solution over the fewest variables, then a weaker one that is consistent with its negation. */
	@Test
	public void strongestFirst() {
		final Term premise = parse("(>= x 0)", "(x Int)");
		final Term conclusion = parse("(>= (+ x y) 0)", "(x Int)", "(y Int)");
		final List<Term> result =
				new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion, Set.of());
		Assert.assertEquals(2, result.size());
		assertEquivalent(premise, parse("(>= y 0)", "(y Int)"), result.get(0));
		assertEquivalent(premise, parse("(>= (+ x y) 0)", "(x Int)", "(y Int)"), result.get(1));
	}

	/**
	 * The example of Dillig et al. over bit-vectors, unsigned. Bit-vectors are bounded, so first come solutions over
	 * one variable (y = 255, x = 0), and last the weakest one, y >= x.
	 */
	@Test
	public void holaExampleBitvector() {
		final Term premise = parse("(bvuge x n)", "(x (_ BitVec 8))", "(n (_ BitVec 8))");
		final Term conclusion = parse("(bvuge y n)", "(y (_ BitVec 8))", "(n (_ BitVec 8))");
		final List<Term> result = new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion,
				Set.of(mScript.variable("n", bitvector8())));
		Assert.assertTrue(result.size() >= 2);
		for (final Term stronger : result.subList(0, result.size() - 1)) {
			Assert.assertEquals("over one variable: " + stronger, 1, stronger.getFreeVars().length);
		}
		assertEquivalent(parse("true"), parse("(bvuge y x)", "(x (_ BitVec 8))", "(y (_ BitVec 8))"),
				result.get(result.size() - 1));
	}

	/** The precondition of a bit-vector assignment, whose value after it is forbidden. */
	@Test
	public void transitionPreconditionBitvector() {
		final Term premise = parse("(= x1 (bvadd x0 y0))", "(x0 (_ BitVec 8))", "(y0 (_ BitVec 8))",
				"(x1 (_ BitVec 8))");
		final Term conclusion = parse("(bvuge x1 (_ bv5 8))", "(x1 (_ BitVec 8))");
		final List<Term> result = new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion,
				Set.of(mScript.variable("x1", bitvector8())));
		Assert.assertFalse(result.isEmpty());
		assertEquivalent(parse("true"), parse("(bvuge (bvadd x0 y0) (_ bv5 8))", "(x0 (_ BitVec 8))",
				"(y0 (_ BitVec 8))"), result.get(0));
	}

	/** A conjunct of the premise without a forbidden variable stays outside of the quantifier, with the same result. */
	@Test
	public void premiseOutsideOfQuantifier() {
		final Term premise = parse("(and (>= x 0) (= x1 (+ x y)))", "(x Int)", "(y Int)", "(x1 Int)");
		final Term conclusion = parse("(>= x1 0)", "(x1 Int)");
		final List<Term> result =
				new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion, Set.of(variable("x1")));
		Assert.assertFalse(result.isEmpty());
		assertEquivalent(parse("(>= x 0)", "(x Int)"), parse("(>= y 0)", "(y Int)"), result.get(0));
	}

	@Test
	public void noSolution() {
		final Term premise = parse("false");
		final Term conclusion = parse("(>= x 0)", "(x Int)");
		Assert.assertTrue(new AbductEnumerator(mServices, mMgdScript).enumerate(premise, conclusion, Set.of())
				.isEmpty());
	}

	/** {@code actual} is equivalent to {@code expected} wherever {@code context} holds. */
	private void assertEquivalent(final Term context, final Term expected, final Term actual) {
		final Term differ = SmtUtils.and(mScript, context,
				SmtUtils.not(mScript, SmtUtils.binaryBooleanEquality(mScript, expected, actual)));
		Assert.assertEquals("expected " + expected + ", got " + actual, LBool.UNSAT,
				SmtUtils.checkSatTerm(mScript, differ));
	}

	private TermVariable variable(final String name) {
		return mScript.variable(name, mScript.sort("Int"));
	}

	private Sort bitvector8() {
		return SmtSortUtils.getBitvectorSort(mScript, 8);
	}

	private Term parse(final String syntax, final String... declarations) {
		if (declarations.length == 0) {
			return TermParseUtils.parseTerm(mScript, syntax);
		}
		final String fullSyntax = "(forall (" + String.join(" ", declarations) + ") " + syntax + ")";
		final QuantifiedFormula quant = (QuantifiedFormula) TermParseUtils.parseTerm(mScript, fullSyntax);
		return CommuhashNormalFormTransformer.apply(mScript, quant.getSubformula());
	}
}
