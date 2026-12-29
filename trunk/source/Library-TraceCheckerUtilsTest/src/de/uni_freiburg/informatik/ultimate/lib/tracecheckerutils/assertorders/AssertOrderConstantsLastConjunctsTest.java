/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the
 * ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE TraceCheckerUtils Library,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the licensors of the
 * ULTIMATE TraceCheckerUtils Library grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders;

import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;
import java.util.Set;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.ConjunctId;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswerRepair;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * The conjunct batches of {@link AssertOrderConstantsLastConjuncts} and their projection to positions.
 */
public class AssertOrderConstantsLastConjunctsTest {

	private Script mScript;
	private Term mX;
	private Term mY;
	private Term mB;

	@Before
	public void setUp() {
		mScript = new NoopScript();
		mScript.setLogic(Logics.QF_LIA);
		final Sort intSort = mScript.sort("Int");
		mScript.declareFun("x", new Sort[0], intSort);
		mScript.declareFun("y", new Sort[0], intSort);
		mScript.declareFun("b", new Sort[0], mScript.sort("Bool"));
		mX = mScript.term("x");
		mY = mScript.term("y");
		mB = mScript.term("b");
	}

	private Term eq(final Term lhs, final Term rhs) {
		return mScript.term("=", lhs, rhs);
	}

	private Term num(final long n) {
		return mScript.numeral(BigInteger.valueOf(n));
	}

	@Test
	public void literalEqualities() {
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, num(5))));
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(num(5), mX)));
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, num(-5))));
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, mScript.term("-", num(5)))));
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mScript.term("-", num(5)), mX)));
		Assert.assertTrue(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, num(0))));
	}

	@Test
	public void otherConjuncts() {
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, mY)));
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(mScript.term("<", mX, num(6))));
		Assert.assertFalse(
				AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mScript.term("+", mX, num(1)), num(5))));
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mX, mScript.term("-", mY))));
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(eq(mB, mScript.term("true"))));
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(mScript.term("not", eq(mX, num(5)))));
		Assert.assertFalse(AssertOrderConstantsLastConjuncts.isLiteralEquality(mScript.term("true")));
	}

	/**
	 * Init (position 0), call (1), guard and literal assignment in one position (2, as {@code assume a < 6; b := 0}
	 * in nested_5), a negative literal (3), a call into the initialization (4).
	 */
	@Test
	public void guardStaysFirstLiteralGoesLast() {
		final List<Term[]> conjuncts = Arrays.asList(new Term[] { eq(mX, num(0)) }, null,
				new Term[] { mScript.term("<", mX, num(6)), eq(mY, num(0)) }, new Term[] { eq(num(-1), mY) }, null);
		final boolean[] inInit = { true, false, false, false, true };
		final List<List<ConjunctId>> raw = AssertOrderConstantsLastConjuncts.conjunctBatches(conjuncts, inInit);
		Assert.assertEquals(List.of(List.of(new ConjunctId(1, 0), new ConjunctId(2, 0))), raw);

		// conjunct-asserting trace checks: the rest is completed as the last batch
		final List<Set<ConjunctId>> conj =
				OracleAnswerRepair.repairConjunctBatches(raw, new int[] { 1, 1, 2, 1, 1 }).batches();
		Assert.assertEquals(List.of(Set.of(new ConjunctId(1, 0), new ConjunctId(2, 0)),
				Set.of(new ConjunctId(0, 0), new ConjunctId(2, 1), new ConjunctId(3, 0), new ConjunctId(4, 0))), conj);

		// Craig: a position goes to the batch of its first named conjunct, so position 2 is in the first batch
		final List<Set<Integer>> positions = OracleAnswerRepair
				.repairLetterBatches(OracleAnswerRepair.projectToPositions(raw), conjuncts.size()).batches();
		Assert.assertEquals(List.of(Set.of(1, 2), Set.of(0, 3, 4)), positions);
	}

	@Test
	public void emptyFirstBatchGivesOneBatch() {
		final List<Term[]> conjuncts =
				Arrays.asList(new Term[] { eq(mX, num(0)) }, new Term[] { eq(mY, num(1)), eq(mX, num(2)) });
		final List<List<ConjunctId>> raw =
				AssertOrderConstantsLastConjuncts.conjunctBatches(conjuncts, new boolean[] { true, false });
		Assert.assertEquals(List.of(List.of(new ConjunctId(0, 0), new ConjunctId(1, 0), new ConjunctId(1, 1))), raw);
	}
}
