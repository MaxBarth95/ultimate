/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCoreParser plug-in.
 *
 * The ULTIMATE StrataCoreParser plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCoreParser plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCoreParser plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCoreParser plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCoreParser plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacore;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.Map.Entry;
import java.util.NavigableMap;
import java.util.TreeMap;

import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;
import com.google.gson.JsonParser;

import de.uni_freiburg.informatik.ultimate.boogie.BoogieLocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;

/**
 * The source map that strataToBoogie writes next to the Boogie file ({@code <out>.bpl.map.json}). It maps each line of
 * the Boogie file to a range in the Strata Core file, and the Boogie identifiers of procedures, variables, constants
 * and functions to their Strata names (see the README of StrataToBoogie, "Usage").
 */
public final class StrataSourceMap {

	private final String mStrataFile;
	private final int mStrataLineCount;
	private final NavigableMap<Integer, LineInfo> mBplLineToInfo;
	private final Map<String, ProcedureInfo> mProcedures;
	private final Map<String, NameInfo> mGlobals;

	private StrataSourceMap(final String strataFile, final int strataLineCount,
			final NavigableMap<Integer, LineInfo> bplLineToInfo, final Map<String, ProcedureInfo> procedures,
			final Map<String, NameInfo> globals) {
		mStrataFile = strataFile;
		mStrataLineCount = strataLineCount;
		mBplLineToInfo = bplLineToInfo;
		mProcedures = procedures;
		mGlobals = globals;
	}

	/**
	 * A range in the Strata file. Lines and columns are 1-based; {@code endColumn} is exclusive.
	 */
	public record StrataRange(int startLine, int startColumn, int endLine, int endColumn) {

		static StrataRange fromJson(final JsonObject obj) {
			return new StrataRange(obj.get("startLine").getAsInt(), obj.get("startColumn").getAsInt(),
					obj.get("endLine").getAsInt(), obj.get("endColumn").getAsInt());
		}
	}

	/**
	 * What the source map says about one line of the Boogie file.
	 *
	 * @param range
	 *            the Strata range of the line
	 * @param label
	 *            the Strata label of the obligation on this line, or null
	 * @param check
	 *            what the check on this line checks, as a noun phrase ("assertion keeps_value"), or null
	 * @param generated
	 *            the kind of statement the exporter generated on this line without a Strata counterpart
	 *            ({@code inoutEntry}, {@code measure}), or null
	 * @param value
	 *            whether the formula on this line is one that Strata uses as a value or condition, which later claims
	 *            can depend on either way, although Boogie states it as an {@code assume} or {@code assert} (the
	 *            conditions of a {@code cfg} branch, the decrease of a loop measure)
	 */
	public record LineInfo(StrataRange range, String label, String check, String generated, boolean value) {

		static LineInfo fromJson(final JsonObject obj) {
			final JsonElement value = obj.get("value");
			return new LineInfo(StrataRange.fromJson(obj), getString(obj, "label"), getString(obj, "check"),
					getString(obj, "generated"), value != null && value.isJsonPrimitive() && value.getAsBoolean());
		}
	}

	/**
	 * The Strata name of a Boogie identifier.
	 *
	 * @param name
	 *            the Strata name
	 * @param kind
	 *            what the identifier is: {@code in}, {@code out}, {@code inout}, {@code inoutEntry} (the entry value of
	 *            an {@code inout} parameter, Strata's {@code old x}), {@code local}, {@code measure} (a loop measure at
	 *            the start of an iteration), {@code constant}, {@code function}; for procedures {@code procedure},
	 *            {@code opaqueBody} or {@code lemma}
	 * @param line
	 *            the Strata line of the declaration, or -1
	 */
	public record NameInfo(String name, String kind, int line) {

		public static final String KIND_INOUT_ENTRY = "inoutEntry";

		static NameInfo fromJson(final JsonObject obj) {
			final JsonElement line = obj.get("line");
			return new NameInfo(obj.get("name").getAsString(), obj.get("kind").getAsString(),
					line == null || line.isJsonNull() ? -1 : line.getAsInt());
		}
	}

	/**
	 * A Boogie procedure: the Strata procedure or lemma it comes from, and its parameters and local variables by
	 * Boogie name.
	 */
	public record ProcedureInfo(NameInfo info, Map<String, NameInfo> variables) {
	}

	/**
	 * Reads a source map.
	 *
	 * @param mapFile
	 *            the {@code .bpl.map.json} file
	 * @param strataFile
	 *            the absolute path of the Strata file, used as file name of all locations
	 * @param strataLineCount
	 *            the number of lines of the Strata file, for the location of the whole file
	 */
	public static StrataSourceMap read(final Path mapFile, final String strataFile, final int strataLineCount)
			throws IOException {
		final NavigableMap<Integer, LineInfo> lines = new TreeMap<>();
		final Map<String, ProcedureInfo> procedures = new HashMap<>();
		final Map<String, NameInfo> globals = new HashMap<>();
		try {
			final JsonObject root =
					JsonParser.parseString(Files.readString(mapFile, StandardCharsets.UTF_8)).getAsJsonObject();
			for (final Entry<String, JsonElement> entry : root.getAsJsonObject("lines").entrySet()) {
				lines.put(Integer.parseInt(entry.getKey()), LineInfo.fromJson(entry.getValue().getAsJsonObject()));
			}
			for (final Entry<String, JsonElement> entry : root.getAsJsonObject("procedures").entrySet()) {
				final JsonObject proc = entry.getValue().getAsJsonObject();
				final Map<String, NameInfo> vars = new HashMap<>();
				for (final Entry<String, JsonElement> var : proc.getAsJsonObject("variables").entrySet()) {
					vars.put(var.getKey(), NameInfo.fromJson(var.getValue().getAsJsonObject()));
				}
				procedures.put(entry.getKey(), new ProcedureInfo(NameInfo.fromJson(proc), vars));
			}
			for (final Entry<String, JsonElement> entry : root.getAsJsonObject("globals").entrySet()) {
				globals.put(entry.getKey(), NameInfo.fromJson(entry.getValue().getAsJsonObject()));
			}
		} catch (final JsonParseException | IllegalStateException | NumberFormatException | ClassCastException
				| UnsupportedOperationException | NullPointerException e) {
			throw new IOException("Malformed source map " + mapFile + ": " + e.getMessage(), e);
		}
		return new StrataSourceMap(strataFile, strataLineCount, lines, procedures, globals);
	}

	/**
	 * @return a new location for the Strata range of the given Boogie line. A line without an entry gets the range of
	 *         the nearest line above it that has one, and the whole file if there is none.
	 */
	public ILocation getLocation(final int bplLine) {
		final Entry<Integer, LineInfo> entry = mBplLineToInfo.floorEntry(bplLine);
		if (entry == null) {
			return getFileLocation();
		}
		return toLocation(mStrataFile, entry.getValue().range());
	}

	/**
	 * @return the entry of exactly this Boogie line, or null
	 */
	public LineInfo getLineInfo(final int bplLine) {
		return mBplLineToInfo.get(bplLine);
	}

	/**
	 * @return the procedures by Boogie name
	 */
	public Map<String, ProcedureInfo> getProcedures() {
		return Collections.unmodifiableMap(mProcedures);
	}

	/**
	 * @return the constants and functions by Boogie name
	 */
	public Map<String, NameInfo> getGlobals() {
		return Collections.unmodifiableMap(mGlobals);
	}

	/**
	 * @return a new location that spans the whole Strata file
	 */
	public ILocation getFileLocation() {
		return getFileLocation(mStrataFile, mStrataLineCount);
	}

	public static ILocation getFileLocation(final String strataFile, final int strataLineCount) {
		return new BoogieLocation(strataFile, 1, Math.max(1, strataLineCount), 1, 1);
	}

	public static ILocation toLocation(final String strataFile, final StrataRange range) {
		return new BoogieLocation(strataFile, range.startLine(), range.endLine(), range.startColumn(),
				range.endColumn());
	}

	private static String getString(final JsonObject obj, final String member) {
		final JsonElement elem = obj.get(member);
		return elem == null || elem.isJsonNull() ? null : elem.getAsString();
	}
}
