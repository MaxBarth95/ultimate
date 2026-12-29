/*
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 * Copyright (C) 2026 LMU Munich
 *
 * This file is part of the ULTIMATE SMTSolverBridge.
 *
 * The ULTIMATE SMTSolverBridge is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SMTSolverBridge is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SMTSolverBridge. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SMTSolverBridge, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SMTSolverBridge grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.smtsolver.external;

import java.io.File;
import java.io.IOException;
import java.math.BigInteger;

import org.junit.After;
import org.junit.Assert;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that {@link SequenceScriptor} finds models of axiomatized sequences, and that it finds none if there is none:
 * it may leave out only axioms that hold for the sequences of Z3.
 */
public class SequenceScriptorTest {

	private static final String Z3 = "z3 -smt2 -in SMTLIB2_COMPLIANT=true smt.auto_config=false smt.mbqi=false";

	private Script mScript;
	private Sort mInt;
	private Sort mSeq;

	@Before
	public void setUp() throws IOException {
		Assume.assumeTrue("z3 is not on the PATH", isZ3OnPath());
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mScript = new SequenceScriptor(Z3, services.getLoggingService().getLogger(getClass()), services, "z3", null);
		mScript.setOption(":produce-models", true);
		mScript.setLogic(Logics.ALL);
		mScript.declareSort("Sequence", 1);
		mInt = mScript.sort("Int");
		mSeq = mScript.sort("Sequence", mInt);
		mScript.declareFun(op("length"), new Sort[] { mSeq }, mInt);
		mScript.declareFun(op("select!"), new Sort[] { mSeq, mInt }, mInt);
		mScript.declareFun(op("build"), new Sort[] { mSeq, mInt }, mSeq);
		mScript.declareFun(op("update!"), new Sort[] { mSeq, mInt, mInt }, mSeq);
		mScript.declareFun(op("empty"), new Sort[0], mSeq);
		mScript.declareFun("x", new Sort[0], mInt);
		mScript.declareFun("s", new Sort[0], mSeq);
	}

	@After
	public void tearDown() {
		if (mScript != null) {
			mScript.exit();
		}
	}

	private static String op(final String name) {
		return "$__mono#Sequence." + name + "#int";
	}

	private Term num(final long value) {
		return mScript.numeral(BigInteger.valueOf(value));
	}

	private Term length(final Term seq) {
		return mScript.term(op("length"), seq);
	}

	private Term build(final Term seq, final Term elem) {
		return mScript.term(op("build"), seq, elem);
	}

	/** {@code forall q, e. length(build(q, e)) = length(q) + increment} */
	private Term lengthOfBuild(final long increment) {
		final TermVariable q = mScript.variable("q", mSeq);
		final TermVariable e = mScript.variable("e", mInt);
		return mScript.quantifier(Script.FORALL, new TermVariable[] { q, e }, mScript.term("=", length(build(q, e)),
				mScript.term("+", length(q), num(increment))));
	}

	/** {@code forall q, i, e. 0 <= i < length(q) ==> select!(update!(q, i, e), i) = e} */
	private Term selectOfUpdate() {
		final TermVariable q = mScript.variable("q", mSeq);
		final TermVariable i = mScript.variable("i", mInt);
		final TermVariable e = mScript.variable("e", mInt);
		final Term inside =
				mScript.term("and", mScript.term("<=", num(0), i), mScript.term("<", i, length(q)));
		return mScript.quantifier(Script.FORALL, new TermVariable[] { q, i, e }, mScript.term("=>", inside, mScript
				.term("=", mScript.term(op("select!"), mScript.term(op("update!"), q, i, e), i), e)));
	}

	@Test
	public void findsModel() {
		mScript.assertTerm(mScript.term("and", lengthOfBuild(1), selectOfUpdate(),
				mScript.term("=", length(mScript.term(op("empty"))), num(0))));
		final Term x = mScript.term("x");
		final Term s = mScript.term("s");
		mScript.assertTerm(mScript.term("=", s, build(build(mScript.term(op("empty")), num(1)), x)));
		mScript.assertTerm(mScript.term("=", mScript.term(op("select!"), s, num(1)), num(5)));
		Assert.assertEquals(LBool.SAT, mScript.checkSat());
		Assert.assertEquals(num(5), mScript.getValue(new Term[] { x }).get(x));
	}

	/** With {@code length(build(q, e)) = length(q) + 2}, there is no model with the sequences of Z3. */
	@Test
	public void keepsAxiomThatDoesNotHold() {
		mScript.assertTerm(mScript.term("and", lengthOfBuild(2), selectOfUpdate()));
		mScript.assertTerm(
				mScript.term("=", mScript.term("s"), build(mScript.term(op("empty")), mScript.term("x"))));
		Assert.assertEquals(LBool.UNKNOWN, mScript.checkSat());
	}

	/** Z3's sequences refute this, but other sequences could satisfy it. */
	@Test
	public void neverSaysUnsat() {
		mScript.assertTerm(mScript.term("=", length(mScript.term(op("empty"))), num(1)));
		Assert.assertEquals(LBool.UNKNOWN, mScript.checkSat());
		Assert.assertEquals(LBool.UNKNOWN, mScript.checkSatAssuming(mScript.term("true")));
	}

	/** An operation without definition, and one with the name of a known operation but another signature. */
	@Test
	public void unknownOperationsStayDeclared() {
		mScript.declareFun(op("sum"), new Sort[] { mSeq }, mInt);
		mScript.declareFun("$__mono#Sequence.length#other", new Sort[] { mSeq }, mScript.sort("Bool"));
		final Term s = mScript.term("s");
		mScript.assertTerm(mScript.term("=", mScript.term(op("sum"), s), num(7)));
		mScript.assertTerm(mScript.term("$__mono#Sequence.length#other", s));
		Assert.assertEquals(LBool.SAT, mScript.checkSat());
		final TermVariable q = mScript.variable("q", mSeq);
		mScript.assertTerm(mScript.quantifier(Script.FORALL, new TermVariable[] { q },
				mScript.term("=", mScript.term(op("sum"), q), length(q))));
		mScript.assertTerm(mScript.term("=", length(s), num(8)));
		Assert.assertNotEquals(LBool.SAT, mScript.checkSat());
	}

	private static boolean isZ3OnPath() {
		for (final String dir : System.getenv("PATH").split(File.pathSeparator)) {
			if (new File(dir, "z3").canExecute()) {
				return true;
			}
		}
		return false;
	}
}
