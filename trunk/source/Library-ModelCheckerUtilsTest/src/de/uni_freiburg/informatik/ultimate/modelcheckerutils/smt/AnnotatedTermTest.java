/*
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

import java.util.List;
import java.util.stream.Collectors;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.CommuhashNormalFormTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.IteRemover;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SubTermFinder;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.PartialQuantifierElimination;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.PrenexNormalForm;
import de.uni_freiburg.informatik.ultimate.logic.AnnotatedTerm;
import de.uni_freiburg.informatik.ultimate.logic.Annotation;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that {@link IteRemover} and the quantifier elimination support quantified formulas with patterns, i.e.,
 * {@link AnnotatedTerm}s with the annotation {@code :pattern}, and reject other annotations.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class AnnotatedTermTest {

	private static final String AXIOM = "(forall ((k Int)) (! (>= (f k) (ite (> k 0) k (- k))) :pattern ((f k))))";

	private IUltimateServiceProvider mServices;
	private Script mScript;
	private ManagedScript mMgdScript;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mScript = UltimateMocks.createZ3Script(LogLevel.INFO);
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		declare("f", "Int", "Int");
		declare("p", "Bool", "Int");
		declare("a", "Int");
		declare("b", "Int");
		declare("c", "Bool");
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	private void declare(final String name, final String resultSort, final String... paramSorts) {
		final Sort[] params = new Sort[paramSorts.length];
		for (int i = 0; i < params.length; i++) {
			params[i] = mScript.sort(paramSorts[i]);
		}
		mScript.declareFun(name, params, mScript.sort(resultSort));
	}

	private Term parse(final String formula) {
		return CommuhashNormalFormTransformer.apply(mScript, TermParseUtils.parseTerm(mScript, formula));
	}

	/** The annotations of all annotated terms in their textual representation, sorted. */
	private static List<String> annotations(final Term term) {
		return SubTermFinder.find(term, AnnotatedTerm.class::isInstance, false).stream()
				.map(x -> annotationsOfRoot((AnnotatedTerm) x)).sorted().collect(Collectors.toList());
	}

	private static String annotationsOfRoot(final AnnotatedTerm term) {
		final Term dummy = term.getTheory().annotatedTerm(term.getAnnotations(), term.getTheory().mTrue);
		return dummy.toStringDirect();
	}

	private void assertEquivalent(final Term expected, final Term actual) {
		Assert.assertEquals("not proven equivalent: " + expected + " and " + actual, LBool.UNSAT,
				SmtUtils.checkEquivalence(expected, actual, mScript));
	}

	private Term checkIteRemover(final String formula, final int expectedAnnotatedTerms) {
		final Term input = parse(formula);
		final Term result = IteRemover.apply(mServices, mMgdScript, input);
		// does not descend into annotations, hence an ite in a pattern is not found
		Assert.assertTrue("ite left in " + result, SmtUtils.extractApplicationTerms("ite", result, false).isEmpty());
		Assert.assertEquals(expectedAnnotatedTerms, annotations(input).size());
		Assert.assertEquals(annotations(input), annotations(result));
		assertEquivalent(input, result);
		return result;
	}

	@Test
	public void iteInBody() {
		final Term result = checkIteRemover(AXIOM, 1);
		Assert.assertNotSame(parse(AXIOM), result);
	}

	@Test
	public void withoutIte() {
		final String formula = "(forall ((k Int)) (! (>= (f k) k) :pattern ((f k))))";
		Assert.assertSame(parse(formula), checkIteRemover(formula, 1));
	}

	@Test
	public void iteInPattern() {
		checkIteRemover("(forall ((k Int)) (! (>= (f (ite c k a)) k) :pattern ((f (ite c k a)) (f k))))", 1);
	}

	@Test
	public void booleanPattern() {
		checkIteRemover("(forall ((k Int)) (! (=> (p (ite c k a)) (p k)) :pattern ((p (ite c k a)) (p k))))", 1);
	}

	@Test
	public void severalPatterns() {
		checkIteRemover("(forall ((k Int) (l Int)) (! (=> (p k) (> (f l) (ite (p l) k l)))"
				+ " :pattern ((f l) (p k)) :pattern ((p l) (f k))))", 1);
	}

	@Test
	public void nestedQuantifiers() {
		checkIteRemover("(and c (not (forall ((k Int)) (! (=> (p k) (exists ((l Int)) "
				+ "(! (= (f l) (ite c k l)) :pattern ((f l))))) :pattern ((p k))))))", 2);
	}

	/** Different subformulas below a connective must not be mixed up. */
	@Test
	public void severalAxioms() {
		checkIteRemover("(and (or c (= (ite c a b) a)) " + AXIOM
				+ " (or (not c) (forall ((k Int)) (! (p (ite (p k) k a)) :pattern ((p k))))))", 2);
	}

	private void checkRejected(final Annotation... annotations) {
		final Term input = mScript.term("and", mScript.term("c"), mScript.annotate(parse("(p a)"), annotations));
		try {
			IteRemover.apply(mServices, mMgdScript, input);
		} catch (final UnsupportedOperationException e) {
			for (final Annotation annotation : annotations) {
				Assert.assertTrue(e.getMessage(), e.getMessage().contains(annotation.getKey()));
			}
			return;
		}
		Assert.fail("not rejected: " + input);
	}

	@Test
	public void rejectNamed() {
		checkRejected(new Annotation(":named", "n"));
	}

	@Test
	public void rejectWeight() {
		checkRejected(new Annotation(":weight", mScript.numeral("3")));
	}

	@Test
	public void rejectPatternWithWeight() {
		checkRejected(new Annotation(":pattern", new Term[] { parse("(p a)") }),
				new Annotation(":weight", mScript.numeral("3")));
	}

	/** As in a strongest postcondition: the old value x is projected, the axiom is a conjunct. */
	private static final String POSTCONDITION =
			"(exists ((x Int)) (and " + AXIOM + " (= a (ite (> x b) x b)) (p x) (> (f x) a)))";

	@Test
	public void eliminateLight() {
		final Term input = parse(POSTCONDITION);
		final Term result = PartialQuantifierElimination.eliminateLight(mServices, mMgdScript, input);
		assertEquivalent(input, result);
		assertEquivalent(input, new PrenexNormalForm(mMgdScript).transform(result));
	}

	@Test
	public void eliminate() {
		final Term input = parse("(exists ((x Int)) (and " + AXIOM + " (= x (+ a 1)) (= b (ite (> x 0) x a))))");
		final Term result = PartialQuantifierElimination.eliminate(mServices, mMgdScript, input,
				SimplificationTechnique.SIMPLIFY_DDA2);
		assertEquivalent(input, result);
		assertEquivalent(input, new PrenexNormalForm(mMgdScript).transform(result));
	}

	@Test
	public void eliminateNegatedAxiom() {
		final Term input = parse("(exists ((x Int)) (and (= x (+ a 1)) (not (forall ((k Int)) "
				+ "(! (> (f k) (ite (> k x) k x)) :pattern ((f k)))))))");
		assertEquivalent(input, PartialQuantifierElimination.eliminateLight(mServices, mMgdScript, input));
	}

	/** The body of a pattern that becomes the operand of a negation, directly and below other connectives. */
	@Test
	public void eliminateNestedNegatedAxioms() {
		final Term input = parse("(exists ((x Int)) (and (= x (+ a 1)) (not (=> (forall ((k Int)) "
				+ "(! (=> (p k) (p x)) :pattern ((p k)))) (or c (not (exists ((k Int)) "
				+ "(! (and (p k) (= k (ite c x b))) :pattern ((p k))))))))))");
		final Term result = PartialQuantifierElimination.eliminateLight(mServices, mMgdScript, input);
		Assert.assertTrue(annotations(result).isEmpty());
		assertEquivalent(input, result);
	}
}
