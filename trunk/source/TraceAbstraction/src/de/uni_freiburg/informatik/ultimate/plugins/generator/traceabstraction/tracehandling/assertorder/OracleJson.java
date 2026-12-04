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

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;
import com.google.gson.JsonParser;
import com.google.gson.JsonPrimitive;

import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.ConjunctId;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleAnswer;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleContext;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleHistoryEntry;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleMode;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.OracleRequest;
import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TraceDescriptions;

/**
 * JSON format of oracle requests and answers (protocol version {@value #VERSION}).
 *
 * <pre>
 * request: {"version": 1, "mode": "PICK"|"LETTER"|"CONJUNCT", "key": ..., "sighting": k,
 *           "candidates": [...],               (PICK only)
 *           "trace": [{"index", "kind", "statement", "source", "target", "loopDepth"}, ...],
 *           "conjuncts": [["...", ...], ...],  (CONJUNCT only; one list per position)
 *           "history": [{"sighting", "module", "order", "length", "asserted", "checkSat", "perfect", optional "interpolants",
 *           "unsatCore", "batches"}, ...],
 *           "pathProgram": "..."}              (only if configured)
 * answer:  {"choice": "OUTSIDE_LOOP_FIRST2"}                       (PICK)
 *          {"batches": [[5, 6], [0, 1, 2]]}                         (LETTER)
 *          {"batches": [[{"pos": 5, "conjunct": 0}, [6, 1]], ...]}  (CONJUNCT; objects or pairs)
 *          optionally with "reason": "..."
 * </pre>
 */
public final class OracleJson {

	public static final int VERSION = 1;

	private OracleJson() {
		// utility class
	}

	public static JsonObject requestToJson(final OracleRequest request) {
		final OracleContext context = request.context();
		final JsonObject result = new JsonObject();
		result.addProperty("version", VERSION);
		result.addProperty("mode", request.mode().toString());
		result.addProperty("key", context.pathProgramKey());
		result.addProperty("sighting", context.sighting());
		if (request.mode() == OracleMode.PICK) {
			result.add("candidates", AssertOrderLog.stringsToJson(context.candidates()));
		}
		result.add("trace", AssertOrderLog.traceToJson(request.trace()));
		if (request.conjuncts() != null) {
			final JsonArray conjuncts = new JsonArray();
			for (final List<String> ofPosition : request.conjuncts()) {
				conjuncts.add(AssertOrderLog.stringsToJson(ofPosition));
			}
			result.add("conjuncts", conjuncts);
		}
		final JsonArray history = new JsonArray();
		for (final OracleHistoryEntry entry : context.history()) {
			final JsonObject jsonEntry = new JsonObject();
			jsonEntry.addProperty("sighting", entry.sighting());
			jsonEntry.addProperty("module", entry.module());
			jsonEntry.addProperty("order", entry.order());
			jsonEntry.addProperty("length", entry.tracePositions());
			jsonEntry.addProperty("asserted", entry.assertedPositions());
			jsonEntry.addProperty("checkSat", entry.checkSats());
			jsonEntry.addProperty("perfect", entry.perfect());
			if (entry.interpolants() != null) {
				jsonEntry.add("interpolants", AssertOrderLog.stringsToJson(entry.interpolants()));
			}
			if (entry.unsatCore() != null) {
				jsonEntry.add("unsatCore", AssertOrderLog.stringsToJson(entry.unsatCore()));
			}
			if (entry.batches() != null) {
				jsonEntry.add("batches", AssertOrderLog.batchesToJson(entry.batches()));
			}
			history.add(jsonEntry);
		}
		result.add("history", history);
		if (context.pathProgram() != null) {
			result.addProperty("pathProgram", context.pathProgram());
		}
		return result;
	}

	/**
	 * @return the key of a request: a hash of its JSON text. Equal requests have equal keys in every run.
	 */
	public static String requestKey(final JsonObject requestJson) {
		return TraceDescriptions.sha256Prefix(AssertOrderLog.toJson(requestJson));
	}

	/**
	 * Parse an answer. Text around the outermost JSON object (e.g. an LLM's explanation) is ignored. Malformed
	 * elements of batches are kept as null, so that the repair counts and drops them.
	 *
	 * @return the answer, or a failure if the text contains no JSON object with the field the mode needs
	 */
	public static OracleAnswer parseAnswer(final String text, final OracleMode mode) {
		if (text == null) {
			return OracleAnswer.failure("empty answer");
		}
		final int start = text.indexOf('{');
		final int end = text.lastIndexOf('}');
		if (start < 0 || end < start) {
			return OracleAnswer.failure("answer contains no JSON object");
		}
		final JsonObject json;
		try {
			final JsonElement element = JsonParser.parseString(text.substring(start, end + 1));
			if (!element.isJsonObject()) {
				return OracleAnswer.failure("answer is not a JSON object");
			}
			json = element.getAsJsonObject();
		} catch (final JsonParseException e) {
			return OracleAnswer.failure("answer is not valid JSON: " + e.getMessage());
		}
		return parseAnswer(json, mode);
	}

	public static OracleAnswer parseAnswer(final JsonObject json, final OracleMode mode) {
		final String reason = getString(json, "reason");
		if (json.has("error")) {
			return OracleAnswer.failure("oracle reported an error: " + getString(json, "error"));
		}
		switch (mode) {
		case PICK: {
			final String choice = getString(json, "choice");
			if (choice == null) {
				return OracleAnswer.failure("answer has no \"choice\"");
			}
			return new OracleAnswer(choice, null, null, reason, null);
		}
		case LETTER: {
			final JsonArray batches = getArray(json, "batches");
			if (batches == null) {
				return OracleAnswer.failure("answer has no \"batches\"");
			}
			final List<List<Integer>> result = new ArrayList<>();
			for (final JsonElement batch : batches) {
				final List<Integer> positions = new ArrayList<>();
				if (batch.isJsonArray()) {
					for (final JsonElement pos : batch.getAsJsonArray()) {
						positions.add(toInt(pos));
					}
				} else {
					// a single position instead of a batch
					positions.add(toInt(batch));
				}
				result.add(positions);
			}
			return new OracleAnswer(null, result, null, reason, null);
		}
		case CONJUNCT: {
			final JsonArray batches = getArray(json, "batches");
			if (batches == null) {
				return OracleAnswer.failure("answer has no \"batches\"");
			}
			final List<List<ConjunctId>> result = new ArrayList<>();
			for (final JsonElement batch : batches) {
				final List<ConjunctId> conjuncts = new ArrayList<>();
				if (batch.isJsonArray()) {
					for (final JsonElement id : batch.getAsJsonArray()) {
						conjuncts.add(toConjunctId(id));
					}
				}
				result.add(conjuncts);
			}
			return new OracleAnswer(null, null, result, reason, null);
		}
		default:
			throw new AssertionError("unknown mode " + mode);
		}
	}

	public static JsonObject answerToJson(final OracleAnswer answer) {
		final JsonObject result = new JsonObject();
		if (answer.choice() != null) {
			result.addProperty("choice", answer.choice());
		}
		if (answer.batches() != null) {
			final JsonArray batches = new JsonArray();
			for (final List<Integer> batch : answer.batches()) {
				final JsonArray jsonBatch = new JsonArray();
				batch.forEach(jsonBatch::add);
				batches.add(jsonBatch);
			}
			result.add("batches", batches);
		}
		if (answer.conjunctBatches() != null) {
			final JsonArray batches = new JsonArray();
			for (final List<ConjunctId> batch : answer.conjunctBatches()) {
				final JsonArray jsonBatch = new JsonArray();
				for (final ConjunctId id : batch) {
					if (id == null) {
						jsonBatch.add((JsonElement) null);
					} else {
						final JsonObject jsonId = new JsonObject();
						jsonId.addProperty("pos", id.pos());
						jsonId.addProperty("conjunct", id.conjunct());
						jsonBatch.add(jsonId);
					}
				}
				batches.add(jsonBatch);
			}
			result.add("batches", batches);
		}
		if (answer.reason() != null) {
			result.addProperty("reason", answer.reason());
		}
		if (answer.error() != null) {
			result.addProperty("error", answer.error());
		}
		return result;
	}

	private static String getString(final JsonObject json, final String member) {
		final JsonElement element = json.get(member);
		if (element == null || element.isJsonNull()) {
			return null;
		}
		return element.isJsonPrimitive() ? element.getAsString() : element.toString();
	}

	private static JsonArray getArray(final JsonObject json, final String member) {
		final JsonElement element = json.get(member);
		return element != null && element.isJsonArray() ? element.getAsJsonArray() : null;
	}

	private static Integer toInt(final JsonElement element) {
		if (element == null || !element.isJsonPrimitive()) {
			return null;
		}
		final JsonPrimitive primitive = element.getAsJsonPrimitive();
		try {
			if (primitive.isNumber()) {
				final double value = primitive.getAsDouble();
				return value == Math.rint(value) && Math.abs(value) < Integer.MAX_VALUE ? (int) value : null;
			}
			if (primitive.isString()) {
				return Integer.valueOf(primitive.getAsString().trim());
			}
		} catch (final NumberFormatException e) {
			return null;
		}
		return null;
	}

	private static ConjunctId toConjunctId(final JsonElement element) {
		Integer pos = null;
		Integer conjunct = null;
		if (element != null && element.isJsonObject()) {
			pos = toInt(element.getAsJsonObject().get("pos"));
			conjunct = toInt(element.getAsJsonObject().get("conjunct"));
		} else if (element != null && element.isJsonArray() && element.getAsJsonArray().size() == 2) {
			pos = toInt(element.getAsJsonArray().get(0));
			conjunct = toInt(element.getAsJsonArray().get(1));
		}
		return pos == null || conjunct == null ? null : new ConjunctId(pos, conjunct);
	}
}
