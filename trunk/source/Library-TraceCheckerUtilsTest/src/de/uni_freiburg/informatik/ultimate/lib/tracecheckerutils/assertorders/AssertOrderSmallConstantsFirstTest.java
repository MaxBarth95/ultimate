/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library plug-in.
 *
 * The ULTIMATE TraceCheckerUtils Library plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceCheckerUtils Library plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceCheckerUtils Library plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceCheckerUtils Library plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders;

import java.math.BigInteger;

import org.junit.Assert;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.QuotedObject;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Tests which statements {@link AssertOrderSmallConstantsFirst} considers to have a large constant.
 */
public class AssertOrderSmallConstantsFirstTest {

	private final Script mScript = new NoopScript();

	public AssertOrderSmallConstantsFirstTest() {
		mScript.setLogic(Logics.ALL);
	}

	private Term lengthEquals(final String literal, final int length) {
		return mScript.term("=", mScript.term("str.len", mScript.string(new QuotedObject(literal))),
				mScript.numeral(BigInteger.valueOf(length)));
	}

	@Test
	public void stringLiteralIsNoLargeConstant() {
		Assert.assertFalse(AssertOrderSmallConstantsFirst.termHasConstantGreaterThan(lengthEquals("100", 3), 10));
	}

	@Test
	public void numberNextToStringLiteralCounts() {
		Assert.assertTrue(AssertOrderSmallConstantsFirst.termHasConstantGreaterThan(lengthEquals("a", 11), 10));
	}
}
