/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.tracehandling.assertorder;

import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;

import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.IAssertOrderOracle;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleMode;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleRequest;

/**
 * Base class of the oracles: translates the request to JSON, computes its key and caches the answer per key, so that
 * all strategy modules that ask the same question in one iteration get the same answer from one oracle call.
 */
public abstract class AbstractJsonOracle implements IAssertOrderOracle {

	protected final ILogger mLogger;
	private final Map<String, OracleAnswer> mCache = new ConcurrentHashMap<>();

	protected AbstractJsonOracle(final ILogger logger) {
		mLogger = logger;
	}

	@Override
	public final OracleAnswer ask(final OracleRequest request) {
		final JsonObject requestJson = OracleJson.requestToJson(request);
		final String key = OracleJson.requestKey(requestJson);
		final OracleAnswer cached = mCache.get(key);
		if (cached != null) {
			mLogger.info("Assertion order oracle: request " + key + " answered from cache");
			return cached;
		}
		OracleAnswer answer;
		try {
			answer = ask(key, requestJson, request.mode());
		} catch (final RuntimeException e) {
			answer = OracleAnswer.failure("oracle failed: " + e);
		}
		if (answer == null) {
			answer = OracleAnswer.failure("no answer");
		}
		mLogger.info("Assertion order oracle: request " + key + " (" + request.mode() + ", sighting "
				+ request.context().sighting() + ", " + request.trace().size() + " positions) answered with "
				+ AssertOrderLog.toJson(OracleJson.answerToJson(answer)));
		mCache.put(key, answer);
		return answer;
	}

	/**
	 * @return the answer to the request with the given key; never throws on a bad answer
	 */
	protected abstract OracleAnswer ask(String key, JsonObject requestJson, OracleMode mode);
}
