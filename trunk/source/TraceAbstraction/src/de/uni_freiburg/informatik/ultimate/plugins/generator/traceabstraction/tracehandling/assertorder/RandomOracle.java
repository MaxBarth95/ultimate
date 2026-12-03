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

import java.util.ArrayList;
import java.util.List;
import java.util.Random;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.ConjunctId;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleMode;

/**
 * Random answers, including invalid ones (out-of-range indices, duplicates, unknown choices, missing fields). Used to
 * test that every answer leads to a sound trace check. Deterministic for a fixed seed and request.
 */
public class RandomOracle extends AbstractJsonOracle {

	private final int mSeed;

	public RandomOracle(final int seed, final ILogger logger) {
		super(logger);
		mSeed = seed;
	}

	@Override
	protected OracleAnswer ask(final String key, final JsonObject requestJson, final OracleMode mode) {
		final Random random = new Random(31L * mSeed + key.hashCode());
		if (random.nextInt(10) == 0) {
			return OracleAnswer.failure("random failure");
		}
		final int length = requestJson.getAsJsonArray("trace").size();
		switch (mode) {
		case PICK: {
			final JsonArray candidates = requestJson.getAsJsonArray("candidates");
			if (candidates.isEmpty() || random.nextInt(5) == 0) {
				return new OracleAnswer("NO_SUCH_ORDER", null, null, "random", null);
			}
			return new OracleAnswer(candidates.get(random.nextInt(candidates.size())).getAsString(), null, null,
					"random", null);
		}
		case LETTER: {
			final List<List<Integer>> batches = new ArrayList<>();
			final int numBatches = random.nextInt(5);
			for (int b = 0; b < numBatches; b++) {
				final List<Integer> batch = new ArrayList<>();
				final int size = random.nextInt(Math.max(1, length));
				for (int i = 0; i < size; i++) {
					// some indices are out of range, some are duplicates
					batch.add(random.nextInt(length + 3) - 1);
				}
				batches.add(batch);
			}
			return new OracleAnswer(null, batches, null, "random", null);
		}
		case CONJUNCT: {
			final JsonArray conjuncts = requestJson.getAsJsonArray("conjuncts");
			final List<List<ConjunctId>> batches = new ArrayList<>();
			final int numBatches = random.nextInt(5);
			for (int b = 0; b < numBatches; b++) {
				final List<ConjunctId> batch = new ArrayList<>();
				final int size = random.nextInt(Math.max(1, length));
				for (int i = 0; i < size; i++) {
					final int pos = random.nextInt(length + 2) - 1;
					final JsonElement ofPos = pos >= 0 && pos < length ? conjuncts.get(pos) : null;
					final int numConjuncts = ofPos == null ? 1 : ofPos.getAsJsonArray().size();
					batch.add(new ConjunctId(pos, random.nextInt(numConjuncts + 1)));
				}
				batches.add(batch);
			}
			return new OracleAnswer(null, null, batches, "random", null);
		}
		default:
			throw new AssertionError("unknown mode " + mode);
		}
	}
}
