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
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;
import com.google.gson.JsonParser;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;

/**
 * A JSON-lines file of recorded oracle answers: one line {"key": ..., "request": ..., "answer": ...} per request.
 * Later lines win over earlier lines with the same key.
 */
public class RecordedAnswers {

	private final String mFile;
	private final Map<String, JsonObject> mAnswers = new HashMap<>();

	public RecordedAnswers(final String file, final ILogger logger) {
		mFile = file;
		final Path path = Path.of(file);
		if (!Files.exists(path)) {
			logger.info("Assertion order oracle answer file " + file + " does not exist (yet)");
			return;
		}
		final List<String> lines;
		try {
			lines = Files.readAllLines(path, StandardCharsets.UTF_8);
		} catch (final IOException e) {
			throw new IllegalArgumentException("Cannot read assertion order oracle answer file " + file, e);
		}
		int lineNumber = 0;
		for (final String line : lines) {
			lineNumber++;
			if (line.isBlank()) {
				continue;
			}
			try {
				final JsonElement element = JsonParser.parseString(line);
				final JsonObject record = element.getAsJsonObject();
				mAnswers.put(record.get("key").getAsString(), record.getAsJsonObject("answer"));
			} catch (final JsonParseException | IllegalStateException | NullPointerException
					| ClassCastException e) {
				logger.warn("Ignoring malformed line " + lineNumber + " of " + file + ": " + e.getMessage());
			}
		}
		logger.info("Read " + mAnswers.size() + " recorded assertion order oracle answers from " + file);
	}

	public synchronized JsonObject get(final String key) {
		return mAnswers.get(key);
	}

	public synchronized void record(final String key, final JsonObject request, final JsonObject answer)
			throws IOException {
		mAnswers.put(key, answer);
		final JsonObject record = new JsonObject();
		record.addProperty("key", key);
		record.add("request", request);
		record.add("answer", answer);
		AssertOrderLog.append(mFile, record);
	}
}
