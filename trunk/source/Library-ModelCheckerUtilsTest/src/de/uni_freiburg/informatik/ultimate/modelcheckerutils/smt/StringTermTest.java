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

import java.util.Collections;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.NonDeclaringTermTransferrer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.Substitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.UltimateNormalFormUtils;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.QuotedObject;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * Terms of the SMT-LIB theory of strings: transfer between scripts, and Ultimate's normal form.
 */
public class StringTermTest {

	private static final String[] TERMS = { "(= s (str.++ \"a\"\"b\" \"\\u{5c}u{41}\" (str.from_code 233)))",
			"(= (str.len \"\\u{e9}\\u{1f600}\") 2)", "(str.in_re s (re.* (re.range \"a\" \"\\u{7a}\")))",
			"(= (str.at s 0) \"\\\")", "(= s \"\")" };

	private IUltimateServiceProvider mServices;
	private Script mSource;
	private Script mZ3;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mSource = new NoopScript();
		mSource.setLogic(Logics.ALL);
		mZ3 = UltimateMocks.createZ3Script(LogLevel.INFO);
		mZ3.setLogic(Logics.ALL);
		for (final Script script : new Script[] { mSource, mZ3 }) {
			script.declareFun("s", Script.EMPTY_SORT_ARRAY, script.sort(SmtSortUtils.STRING_SORT));
		}
	}

	@After
	public void tearDown() {
		mZ3.exit();
	}

	@Test
	public void sortsOfTheTheoryOfStrings() {
		Assert.assertTrue(SmtSortUtils.isStringSort(mSource.sort("String")));
		Assert.assertTrue(SmtSortUtils.isRegLanSort(mSource.sort("RegLan")));
		Assert.assertFalse(SmtSortUtils.isStringSort(mSource.sort("RegLan")));
		final Script noStrings = new NoopScript();
		noStrings.setLogic(Logics.QF_UF);
		noStrings.declareSort("String", 0);
		Assert.assertFalse(SmtSortUtils.isStringSort(noStrings.sort("String")));
	}

	@Test
	public void transferToZ3() {
		final NonDeclaringTermTransferrer transferrer = new NonDeclaringTermTransferrer(mZ3);
		for (final String text : TERMS) {
			final Term source = TermParseUtils.parseTerm(mSource, text);
			final Term transferred = transferrer.transform(source);
			Assert.assertEquals(text, source.toString(), transferred.toString());
			Assert.assertSame(text, mZ3.getTheory(), transferred.getTheory());
		}
	}

	@Test
	public void z3ReadsTransferredLiteralsAsTheyAreMeant() {
		final NonDeclaringTermTransferrer transferrer = new NonDeclaringTermTransferrer(mZ3);
		// the escapes u{e9} and u{1f600} are one character each; the backslash of u{5c} starts no escape
		final Term valid = TermParseUtils.parseTerm(mSource,
				"(and (= (str.len \"\\u{e9}\\u{1f600}\") 2) (= (str.len \"\\u{5c}u{41}\") 6)"
						+ " (= (str.to_code \"\\u{e9}\") 233) (= (str.len \"a\"\"b\") 3))");
		mZ3.push(1);
		mZ3.assertTerm(SmtUtils.not(mZ3, transferrer.transform(valid)));
		Assert.assertEquals(LBool.UNSAT, mZ3.checkSat());
		mZ3.pop(1);
	}

	@Test
	public void stringTermsRespectUltimateNormalForm() {
		final ManagedScript mgdScript = new ManagedScript(mServices, mZ3);
		final Sort stringSort = mZ3.sort(SmtSortUtils.STRING_SORT);
		final Term s = mZ3.term("s");
		final Term value = mZ3.string(new QuotedObject("\\u0041", true));
		for (final String text : TERMS) {
			final Term term = TermParseUtils.parseTerm(mZ3, text);
			Assert.assertTrue(text, UltimateNormalFormUtils.respectsUltimateNormalForm(term));
			final Term substituted = Substitution.apply(mgdScript, Collections.singletonMap(s, value), term);
			Assert.assertTrue(text, UltimateNormalFormUtils.respectsUltimateNormalForm(substituted));
		}
		Assert.assertSame(stringSort, value.getSort());
		Assert.assertEquals("\"A\"", value.toString());
	}
}
