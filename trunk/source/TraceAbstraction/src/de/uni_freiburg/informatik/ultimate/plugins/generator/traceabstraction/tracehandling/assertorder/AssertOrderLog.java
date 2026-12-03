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

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;

import com.google.gson.Gson;
import com.google.gson.GsonBuilder;
import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders.oracle.TracePosition;

/**
 * Appends JSON lines to the assertion order log. All writes go through one lock, so several CEGAR loops (or threads)
 * may log to the same file.
 */
public final class AssertOrderLog {

	private static final Object LOCK = new Object();
	private static final Gson GSON = new GsonBuilder().disableHtmlEscaping().serializeNulls().create();

	private AssertOrderLog() {
		// utility class
	}

	/**
	 * Append one JSON object as one line to the given file.
	 *
	 * @throws IOException
	 *             if the file cannot be written
	 */
	public static void append(final String file, final JsonObject record) throws IOException {
		final String line = GSON.toJson(record) + System.lineSeparator();
		synchronized (LOCK) {
			Files.writeString(Path.of(file), line, StandardCharsets.UTF_8, StandardOpenOption.CREATE,
					StandardOpenOption.APPEND);
		}
	}

	public static String toJson(final JsonElement element) {
		return GSON.toJson(element);
	}

	/**
	 * @return the batches as a JSON array of arrays, each batch sorted
	 */
	public static JsonArray batchesToJson(final List<Set<Integer>> batches) {
		final JsonArray result = new JsonArray();
		for (final Set<Integer> batch : batches) {
			final JsonArray jsonBatch = new JsonArray();
			for (final Integer pos : new TreeSet<>(batch)) {
				jsonBatch.add(pos);
			}
			result.add(jsonBatch);
		}
		return result;
	}

	public static JsonArray traceToJson(final Collection<TracePosition> positions) {
		final JsonArray result = new JsonArray();
		for (final TracePosition pos : positions) {
			result.add(tracePositionToJson(pos));
		}
		return result;
	}

	public static JsonObject tracePositionToJson(final TracePosition pos) {
		final JsonObject result = new JsonObject();
		result.addProperty("index", pos.index());
		result.addProperty("kind", pos.kind());
		result.addProperty("statement", pos.statement());
		result.addProperty("source", pos.source());
		result.addProperty("target", pos.target());
		result.addProperty("loopDepth", pos.loopDepth());
		return result;
	}

	public static JsonArray stringsToJson(final Collection<String> strings) {
		final JsonArray result = new JsonArray();
		new ArrayList<>(strings).forEach(result::add);
		return result;
	}
}
