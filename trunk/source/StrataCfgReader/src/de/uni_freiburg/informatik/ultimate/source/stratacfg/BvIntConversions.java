/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCfgReader plug-in.
 *
 * The ULTIMATE StrataCfgReader plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCfgReader plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCfgReader plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCfgReader plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCfgReader plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacfg;

import java.math.BigInteger;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.BitvectorUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermTransformer;

/**
 * Replaces the conversions between bit-vectors and integers, {@code (bv2nat x)} and {@code ((_ nat2bv n) i)}, by
 * formulas without them: not every solver of Ultimate knows them (MathSAT knows neither, Z3 only {@code bv2nat}).
 *
 * <ul>
 * <li>{@code (bv2nat x)} for {@code x} of width n is the sum over the bits k of x of
 * {@code (ite (= ((_ extract k k) x) #b1) 2^k 0)}.</li>
 * <li>{@code ((_ nat2bv n) i)} is the concatenation of the bits k from n-1 down to 0, bit k being
 * {@code (ite (>= (mod i 2^(k+1)) 2^k) #b1 #b0)}.</li>
 * </ul>
 * The parser knows the two symbols as {@code bv2nat} and {@code nat2bv}; {@link Smt27Rewriter} writes the SMT-LIB 2.7
 * symbols {@code ubv_to_int}, {@code sbv_to_int} and {@code int_to_bv} with them.
 *
 * The formulas are exact but hard for the solvers beyond small widths: with 32 bits, MathSAT (which the bit-vector
 * strategies ask first, without a timeout) does not decide even simple bounds such as {@code (< (bv2nat x) 0)}, and
 * neither MathSAT nor Z3 decides {@code (= ((_ nat2bv 32) (bv2nat x)) x)}. Both solvers decide such formulas quickly
 * with their own symbols, which Ultimate cannot send them yet.
 */
public final class BvIntConversions extends TermTransformer {

	static final String BV2NAT = "bv2nat";
	static final String NAT2BV = "nat2bv";

	private final Script mScript;

	private BvIntConversions(final Script script) {
		mScript = script;
	}

	/**
	 * @return {@code term} without {@code bv2nat} and {@code nat2bv}
	 */
	public static Term eliminate(final Script script, final Term term) {
		return new BvIntConversions(script).transform(term);
	}

	@Override
	public void convertApplicationTerm(final ApplicationTerm appTerm, final Term[] newArgs) {
		final FunctionSymbol fun = appTerm.getFunction();
		if (fun.isIntern() && newArgs.length == 1) {
			if (BV2NAT.equals(fun.getName())) {
				setResult(bv2nat(newArgs[0]));
				return;
			}
			if (NAT2BV.equals(fun.getName())) {
				setResult(nat2bv(newArgs[0], Integer.parseInt(appTerm.getSort().getIndices()[0])));
				return;
			}
		}
		super.convertApplicationTerm(appTerm, newArgs);
	}

	private Term bv2nat(final Term x) {
		final int width = Integer.parseInt(x.getSort().getIndices()[0]);
		final Term one = bit(BigInteger.ONE);
		final Term zero = SmtUtils.constructIntValue(mScript, BigInteger.ZERO);
		final Term[] summands = new Term[width];
		for (int k = 0; k < width; k++) {
			final String index = String.valueOf(k);
			final Term bit = mScript.term("extract", new String[] { index, index }, null, x);
			summands[k] = mScript.term("ite", mScript.term("=", bit, one),
					SmtUtils.constructIntValue(mScript, BigInteger.TWO.pow(k)), zero);
		}
		return width == 1 ? summands[0] : mScript.term("+", summands);
	}

	private Term nat2bv(final Term i, final int width) {
		final Term one = bit(BigInteger.ONE);
		final Term zero = bit(BigInteger.ZERO);
		Term result = null;
		for (int k = 0; k < width; k++) {
			final Term set = mScript.term(">=",
					mScript.term("mod", i, SmtUtils.constructIntValue(mScript, BigInteger.TWO.pow(k + 1))),
					SmtUtils.constructIntValue(mScript, BigInteger.TWO.pow(k)));
			final Term bit = mScript.term("ite", set, one, zero);
			result = result == null ? bit : mScript.term("concat", bit, result);
		}
		return result;
	}

	/** A bit-vector of width 1, in Ultimate's normal form. */
	private Term bit(final BigInteger value) {
		return BitvectorUtils.constructTerm(mScript, value, SmtSortUtils.getBitvectorSort(mScript, 1));
	}
}
