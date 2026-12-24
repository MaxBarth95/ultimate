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

import org.junit.Assert;
import org.junit.Assume;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.DataType;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Tests that the testers of datatypes, {@code (_ is C)}, reach the solvers in a form they understand: Z3 rejects
 * {@code (_ is C)} when the datatype of {@code C} has parameters and is used at two sorts, and knows neither
 * {@code (_ is C)} nor {@code is-C} before some command has named the sort at which it is used.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class DatatypeTesterSendTest {

	private static final String Z3 = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";
	private static final String CVC5 = "cvc5 --incremental --print-success --lang smt";

	/**
	 * Declares {@code (L T)} with {@code Nil} and {@code (Cons (hd T) (tl (L T)))}, a sort {@code S}, and
	 * {@code a : (L Int)} and {@code b : (L S)}.
	 */
	private static void declare(final Script script) {
		script.setLogic(Logics.ALL);
		script.declareSort("S", 0);
		final DataType list = script.datatype("L", 1);
		final Sort[] params = script.sortVariables("T");
		final Sort listOfT = script.sort("L", params);
		final DataType.Constructor nil = script.constructor("Nil", new String[0], new Sort[0]);
		final DataType.Constructor cons =
				script.constructor("Cons", new String[] { "hd", "tl" }, new Sort[] { params[0], listOfT });
		script.declareDatatypes(new DataType[] { list }, new DataType.Constructor[][] { { nil, cons } },
				new Sort[][] { params });
		script.declareFun("a", Script.EMPTY_SORT_ARRAY, script.sort("L", script.sort("Int")));
		script.declareFun("b", Script.EMPTY_SORT_ARRAY, script.sort("L", script.sort("S")));
	}

	private static Term is(final Script script, final String constructor, final Term term) {
		return script.term("is", new String[] { constructor }, null, term);
	}

	@Test
	public void printsSignatureOnlyWhenAsked() {
		final Script script = new NoopScript();
		declare(script);
		final Term tester = is(script, "Cons", script.term("a"));
		final StringBuilder standard = new StringBuilder();
		new BvIntConversionPrintTerm(null, "test", false).append(standard, tester);
		Assert.assertEquals("((_ is Cons) a)", standard.toString());
		final StringBuilder z3 = new StringBuilder();
		new BvIntConversionPrintTerm(null, "test", true).append(z3, tester);
		Assert.assertEquals("((_ is (Cons (Int (L Int)) (L Int))) a)", z3.toString());
		final StringBuilder nullary = new StringBuilder();
		new BvIntConversionPrintTerm(null, "test", true).append(nullary, is(script, "Nil", script.term("b")));
		Assert.assertEquals("((_ is (Nil () (L S))) b)", nullary.toString());
		Assert.assertTrue(BvIntConversionDetector.containsTester(script.term("not", tester)));
		Assert.assertFalse(BvIntConversionDetector.containsTester(script.term("a")));
	}

	@Test
	public void z3() throws IOException {
		check(Z3);
	}

	@Test
	public void cvc5() throws IOException {
		check(CVC5);
	}

	/**
	 * a is a Cons with head 1 and b is Nil, so a cannot be Nil.
	 */
	private static void check(final String command) throws IOException {
		final Scriptor solver = createSolver(command);
		try {
			declare(solver);
			final Term a = solver.term("a");
			solver.assertTerm(is(solver, "Cons", a));
			solver.assertTerm(is(solver, "Nil", solver.term("b")));
			solver.assertTerm(solver.term("=", solver.term("hd", a), solver.numeral(BigInteger.ONE)));
			Assert.assertEquals(LBool.SAT, solver.checkSat());
			Assert.assertEquals(LBool.UNSAT, solver.checkSatAssuming(is(solver, "Nil", a)));
		} finally {
			solver.exit();
		}
	}

	@Test
	public void z3SortOnlyInTerm() throws IOException {
		checkSortOnlyInTerm(Z3);
	}

	@Test
	public void cvc5SortOnlyInTerm() throws IOException {
		checkSortOnlyInTerm(CVC5);
	}

	/**
	 * No declaration names the sort {@code (pair Int Int)}: it occurs only as the sort of the tested term.
	 * {@code Mono} has no parameters.
	 */
	private static void checkSortOnlyInTerm(final String command) throws IOException {
		final Scriptor solver = createSolver(command);
		try {
			solver.setLogic(Logics.ALL);
			final Sort[] params = solver.sortVariables("A", "B");
			solver.declareDatatypes(new DataType[] { solver.datatype("pair", 2) },
					new DataType.Constructor[][] {
							{ solver.constructor("MkPair", new String[] { "fst", "snd" }, params) } },
					new Sort[][] { params });
			final Sort intSort = solver.sort("Int");
			solver.declareDatatype(solver.datatype("Mono", 0),
					new DataType.Constructor[] { solver.constructor("None", new String[0], new Sort[0]),
							solver.constructor("Some", new String[] { "val" }, new Sort[] { intSort }) });
			final Term one = solver.numeral(BigInteger.ONE);
			Assert.assertEquals(LBool.UNSAT,
					solver.checkSatAssuming(solver.term("not", is(solver, "MkPair", solver.term("MkPair", one, one)))));
			solver.assertTerm(is(solver, "MkPair", solver.term("MkPair", one, one)));
			solver.assertTerm(is(solver, "Some", solver.term("Some", one)));
			Assert.assertEquals(LBool.SAT, solver.checkSat());
			Assert.assertEquals(LBool.UNSAT, solver.checkSatAssuming(is(solver, "None", solver.term("Some", one))));
		} finally {
			solver.exit();
		}
	}

	private static Scriptor createSolver(final String command) throws IOException {
		Assume.assumeTrue(command + " is not on the PATH", onPath(command));
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(DatatypeTesterSendTest.class);
		final File dump = File.createTempFile("tester", ".smt2");
		dump.deleteOnExit();
		return new Scriptor(command, logger, services, command.split(" ")[0], dump.getAbsolutePath());
	}

	private static boolean onPath(final String command) {
		final String binary = command.split(" ")[0];
		for (final String dir : System.getenv("PATH").split(File.pathSeparator)) {
			if (new File(dir, binary).canExecute()) {
				return true;
			}
		}
		return false;
	}
}
