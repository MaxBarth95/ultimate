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

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.TraceCheckReasonUnknown;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.TraceCheckReasonUnknown.ExceptionHandlingCategory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.TraceCheckReasonUnknown.Reason;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.QuotedObject;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * cvc5 rejects every query with a free symbol of sort {@code RegLan}. The trace check must classify that error as a
 * known one to ignore, so that a refinement strategy tries the next solver (z3). z3 decides such a query when it does
 * not need a value for the {@code RegLan} symbol, e.g. unsatisfiability by congruence as in a trace
 * {@code assume s in r; assume s == "a"; assert "a" in r}; a satisfiable one it answers unknown.
 * <p>
 * Needs {@code z3} and {@code cvc5} on the path.
 */
public class RegLanVariableTest {

	@Test
	public void cvc5ErrorIsKnownAndIgnored() {
		final Script cvc5 = UltimateMocks.createCVC5Script(LogLevel.INFO);
		assertMembership(cvc5);
		final SMTLIBException error;
		try {
			error = Assert.assertThrows(SMTLIBException.class, cvc5::checkSat);
		} catch (final AssertionError e) {
			cvc5.exit();
			throw e;
		}
		// no exit: cvc5 ends its process after this error (exit code 1), and the process monitor removes it
		final TraceCheckReasonUnknown reason = TraceCheckReasonUnknown.constructReasonUnknown(error);
		Assert.assertEquals(Reason.UNSUPPORTED_REGLAN_VARIABLES, reason.getReason());
		Assert.assertEquals(ExceptionHandlingCategory.KNOWN_IGNORE, reason.getExceptionHandlingCategory());
	}

	@Test
	public void z3DecidesUnsatisfiabilityByCongruence() {
		final Script z3 = UltimateMocks.createZ3Script(LogLevel.INFO);
		try {
			assertMembership(z3);
			final Script s = z3;
			s.declareFun("s", Script.EMPTY_SORT_ARRAY, s.sort(SmtSortUtils.STRING_SORT));
			s.assertTerm(s.term("str.in_re", s.term("s"), s.term("r")));
			s.assertTerm(s.term("=", s.term("s"), s.string(new QuotedObject("a", true))));
			s.assertTerm(s.term("not", s.term("str.in_re", s.string(new QuotedObject("a", true)), s.term("r"))));
			Assert.assertEquals(LBool.UNSAT, z3.checkSat());
		} finally {
			z3.exit();
		}
	}

	@Test
	public void z3AnswersUnknownOnSatisfiableMembership() {
		final Script z3 = UltimateMocks.createZ3Script(LogLevel.INFO);
		try {
			assertMembership(z3);
			Assert.assertEquals(LBool.UNKNOWN, z3.checkSat());
		} finally {
			z3.exit();
		}
	}

	@Test
	public void otherErrorsKeepTheirCategory() {
		final TraceCheckReasonUnknown reason = TraceCheckReasonUnknown
				.constructReasonUnknown(new SMTLIBException("Regular expression variables are not supported"));
		Assert.assertEquals(Reason.SOLVER_CRASH_OTHER, reason.getReason());
		Assert.assertEquals(ExceptionHandlingCategory.UNKNOWN, reason.getExceptionHandlingCategory());
	}

	/** {@code (str.in_re "a" r)} for a free {@code r} of sort {@code RegLan}: satisfiable, e.g. with {@code r = re.all}. */
	private static void assertMembership(final Script script) {
		script.setLogic(Logics.ALL);
		script.declareFun("r", Script.EMPTY_SORT_ARRAY, script.sort(SmtSortUtils.REGLAN_SORT));
		final Term r = script.term("r");
		script.assertTerm(script.term("str.in_re", script.string(new QuotedObject("a", true)), r));
	}
}
