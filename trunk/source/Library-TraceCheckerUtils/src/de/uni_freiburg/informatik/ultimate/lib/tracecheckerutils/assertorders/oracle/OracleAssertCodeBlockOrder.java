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

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle;

import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.tracecheck.ITraceCheckPreferences.AssertCodeBlockOrderType;

/**
 * An oracle assertion order ({@link AssertCodeBlockOrderType#isOracleOrder()}) together with the oracle to ask, what
 * the CEGAR loop knows about the path program, and the order to use if the oracle gives no usable answer.
 */
public class OracleAssertCodeBlockOrder extends AssertCodeBlockOrder {

	private final IAssertOrderOracle mOracle;
	private final OracleContext mContext;
	private final AssertCodeBlockOrder mFallback;

	public OracleAssertCodeBlockOrder(final AssertCodeBlockOrderType type, final IAssertOrderOracle oracle,
			final OracleContext context, final AssertCodeBlockOrder fallback) {
		super(type);
		if (!type.isOracleOrder()) {
			throw new IllegalArgumentException("not an oracle order: " + type);
		}
		if (fallback == null || fallback.getAssertCodeBlockOrderType().isOracleOrder()) {
			throw new IllegalArgumentException("fallback must be a non-oracle order: " + fallback);
		}
		mOracle = oracle;
		mContext = context;
		mFallback = fallback;
	}

	public IAssertOrderOracle getOracle() {
		return mOracle;
	}

	public OracleContext getContext() {
		return mContext;
	}

	public AssertCodeBlockOrder getFallback() {
		return mFallback;
	}

	public OracleMode getMode() {
		return switch (getAssertCodeBlockOrderType()) {
		case LLM_PICK_EXISTING -> OracleMode.PICK;
		case LLM_LETTER_ORDER -> OracleMode.LETTER;
		case LLM_CONJUNCT_ORDER -> OracleMode.CONJUNCT;
		default -> throw new AssertionError("not an oracle order: " + getAssertCodeBlockOrderType());
		};
	}
}
