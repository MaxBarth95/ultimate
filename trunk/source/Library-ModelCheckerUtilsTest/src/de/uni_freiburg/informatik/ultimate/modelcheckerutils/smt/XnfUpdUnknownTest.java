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

import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.XnfUpd;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.logic.WrapperScript;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * {@link XnfUpd} when the solver answers {@code unknown} for a dual junct without variables: the junct must stay as
 * it is, while the other dual juncts are still handled. The script answers {@code unknown} to every check whose
 * assertions contain {@code str.in_re} and asks z3 otherwise.
 */
public class XnfUpdUnknownTest {

	/** Ground and unsatisfiable, but the script answers unknown. */
	private static final String GROUND = "(str.in_re \"ab\" (re.* (str.to_re \"a\")))";

	private IUltimateServiceProvider mServices;
	private UnknownForRegexScript mScript;
	private ManagedScript mMgdScript;
	private TermVariable mX;
	private TermVariable mY;

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mScript = new UnknownForRegexScript(UltimateMocks.createZ3Script(LogLevel.INFO));
		mScript.setLogic(Logics.ALL);
		mMgdScript = new ManagedScript(mServices, mScript);
		mX = mScript.variable("x", mScript.sort("Int"));
		mY = mScript.variable("y", mScript.sort("Int"));
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	@Test
	public void unknownIsReallyAnswered() {
		Assert.assertEquals(LBool.UNKNOWN, SmtUtils.checkSatTerm(mScript, ground()));
	}

	/** exists x. GROUND and x > 0: x > 0 is dropped as satisfiable, GROUND stays. */
	@Test
	public void existsKeepsUnknownGroundJunct() {
		final Set<TermVariable> eliminatees = new HashSet<>(Arrays.asList(mX));
		final Term[] result = eliminate(QuantifiedFormula.EXISTS, eliminatees, ground(), positive(mX));
		Assert.assertEquals(Arrays.asList(ground()), Arrays.asList(result));
		Assert.assertTrue(eliminatees.isEmpty());
	}

	/** forall x. GROUND or x > 0: x > 0 is dropped as not valid, GROUND stays. */
	@Test
	public void forallKeepsUnknownGroundJunct() {
		final Set<TermVariable> eliminatees = new HashSet<>(Arrays.asList(mX));
		final Term[] result = eliminate(QuantifiedFormula.FORALL, eliminatees, ground(), positive(mX));
		Assert.assertEquals(Arrays.asList(ground()), Arrays.asList(result));
		Assert.assertTrue(eliminatees.isEmpty());
	}

	/** exists x. GROUND and x > 0 and y > 0: only x > 0 is dropped. */
	@Test
	public void existsKeepsUnknownGroundJunctAndUnremovableJunct() {
		final Set<TermVariable> eliminatees = new HashSet<>(Arrays.asList(mX));
		final Term[] result = eliminate(QuantifiedFormula.EXISTS, eliminatees, ground(), positive(mX), positive(mY));
		Assert.assertEquals(new HashSet<>(Arrays.asList(ground(), positive(mY))), new HashSet<>(Arrays.asList(result)));
		Assert.assertTrue(eliminatees.isEmpty());
	}

	/** exists x. GROUND and x > y: nothing can be dropped, the dual juncts stay as they are. */
	@Test
	public void existsWithoutRemovableJunct() {
		final Set<TermVariable> eliminatees = new HashSet<>(Arrays.asList(mX));
		final Term greater = mScript.term(">", mX, mY);
		final Term[] result = eliminate(QuantifiedFormula.EXISTS, eliminatees, ground(), greater);
		Assert.assertEquals(Arrays.asList(ground(), greater), Arrays.asList(result));
		Assert.assertEquals(new HashSet<>(Arrays.asList(mX)), eliminatees);
	}

	private Term[] eliminate(final int quantifier, final Set<TermVariable> eliminatees, final Term... dualJuncts) {
		return new XnfUpd(mMgdScript, mServices).tryToEliminate(quantifier, dualJuncts, eliminatees);
	}

	private Term ground() {
		return TermParseUtils.parseTerm(mScript, GROUND);
	}

	private Term positive(final TermVariable var) {
		return mScript.term(">", var, mScript.numeral("0"));
	}

	/**
	 * Answers {@code unknown} to {@code check-sat} if an assertion on the stack contains {@code str.in_re}; passes
	 * everything else to the wrapped script.
	 */
	private static final class UnknownForRegexScript extends WrapperScript {
		private final ArrayDeque<Boolean> mRegexPerLevel = new ArrayDeque<>();

		UnknownForRegexScript(final Script wrapped) {
			super(wrapped);
			mRegexPerLevel.push(false);
		}

		@Override
		public void push(final int levels) {
			super.push(levels);
			for (int i = 0; i < levels; i++) {
				mRegexPerLevel.push(mRegexPerLevel.peek());
			}
		}

		@Override
		public void pop(final int levels) {
			super.pop(levels);
			for (int i = 0; i < levels; i++) {
				mRegexPerLevel.pop();
			}
		}

		@Override
		public LBool assertTerm(final Term term) {
			// Util.checkSat asserts a let term, which SubTermFinder does not walk
			if (term.toStringDirect().contains("str.in_re")) {
				mRegexPerLevel.pop();
				mRegexPerLevel.push(true);
			}
			return super.assertTerm(term);
		}

		@Override
		public LBool checkSat() {
			if (mRegexPerLevel.peek()) {
				return LBool.UNKNOWN;
			}
			return super.checkSat();
		}
	}
}
