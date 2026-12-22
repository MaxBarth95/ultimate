/*
 * Copyright (C) 2026 University of Freiburg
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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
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

import java.io.IOException;
import java.util.Map;

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.QuotedObject;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Values of sort {@code String} from live solvers, through {@link Scriptor} and {@link NonIncrementalScriptor}: each
 * value must be the canonical literal the constraint forces, also for quotes, backslashes, characters outside ASCII
 * and code points above the Basic Multilingual Plane. Values of sort {@code RegLan} are refused.
 * <p>
 * Needs {@code z3} and {@code cvc5} on the path.
 */
public class StringValueTest {

	private static final String Z3 = "z3 SMTLIB2_COMPLIANT=true -memory:2024 -smt2 -in";
	private static final String CVC5 = "cvc5 --incremental --print-success --lang smt --tlimit-per=12000";

	/** {@code q"} then the characters 0x0, 0xe9 and a backslash. */
	private static final String SPECIAL = "q\"\\u{0}\\u{e9}\\u{5c}";
	/** U+1F600, one character above the Basic Multilingual Plane. */
	private static final String ASTRAL = "\\u{1f600}";

	@Test
	public void z3Incremental() throws IOException {
		checkValues(createScriptor(Z3));
	}

	@Test
	public void cvc5Incremental() throws IOException {
		checkValues(createScriptor(CVC5));
	}

	@Test
	public void z3NonIncremental() throws IOException {
		checkValues(createNonIncrementalScriptor(Z3));
	}

	@Test
	public void cvc5NonIncremental() throws IOException {
		checkValues(createNonIncrementalScriptor(CVC5));
	}

	@Test
	public void regLanValueIsRefused() throws IOException {
		for (final Script script : new Script[] { createScriptor(Z3), createNonIncrementalScriptor(Z3) }) {
			try {
				init(script);
				final Sort regLan = script.sort("RegLan");
				script.declareFun("r", new Sort[0], regLan);
				Assert.assertEquals(LBool.SAT, script.checkSat());
				final Term r = script.term("r");
				Assert.assertThrows(UnsupportedOperationException.class, () -> script.getValue(new Term[] { r }));
			} finally {
				script.exit();
			}
		}
	}

	private static void init(final Script script) {
		script.setOption(":produce-models", true);
		script.setLogic(Logics.ALL);
	}

	private static Term literal(final Script script, final String smtlib26Content) {
		return script.string(new QuotedObject(smtlib26Content, true));
	}

	private static void checkValues(final Script script) {
		try {
			init(script);
			final Sort string = script.sort("String");
			script.declareFun("x", new Sort[0], string);
			script.declareFun("y", new Sort[0], string);
			script.declareFun("z", new Sort[0], string);
			final Term x = script.term("x");
			final Term y = script.term("y");
			final Term z = script.term("z");
			// x is SPECIAL, y the digits whose integer value is 42 with length 3, i.e. "042", z is ASTRAL
			script.assertTerm(script.term("=", x, literal(script, SPECIAL)));
			script.assertTerm(script.term("=", script.term("str.len", y), script.numeral("3")));
			script.assertTerm(script.term("=", script.term("str.to_int", y), script.numeral("42")));
			script.assertTerm(script.term("=", script.term("str.len", z), script.numeral("1")));
			script.assertTerm(script.term("=", script.term("str.to_code", z), script.numeral("128512")));
			Assert.assertEquals(LBool.SAT, script.checkSat());
			final Map<Term, Term> values = script.getValue(new Term[] { x, y, z });
			Assert.assertSame(literal(script, SPECIAL), values.get(x));
			Assert.assertSame(literal(script, "042"), values.get(y));
			Assert.assertSame(literal(script, ASTRAL), values.get(z));
		} finally {
			script.exit();
		}
	}

	private static Script createScriptor(final String command) throws IOException {
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(StringValueTest.class);
		return new Scriptor(command, logger, services, "SMT solver", null);
	}

	private static Script createNonIncrementalScriptor(final String command) throws IOException {
		final IUltimateServiceProvider services = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		final ILogger logger = services.getLoggingService().getLogger(StringValueTest.class);
		return new NonIncrementalScriptor(command, logger, services, "SMT solver", false, null, null, null);
	}
}
