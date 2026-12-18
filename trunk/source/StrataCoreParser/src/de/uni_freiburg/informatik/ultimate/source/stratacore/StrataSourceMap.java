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
 * the Boogie file to a range in the Strata Core file.
 */
public final class StrataSourceMap {

	private final String mStrataFile;
	private final int mStrataLineCount;
	private final NavigableMap<Integer, StrataRange> mBplLineToRange;

	private StrataSourceMap(final String strataFile, final int strataLineCount,
			final NavigableMap<Integer, StrataRange> bplLineToRange) {
		mStrataFile = strataFile;
		mStrataLineCount = strataLineCount;
		mBplLineToRange = bplLineToRange;
	}

	/**
	 * A range in the Strata file. Lines and columns are 1-based; {@code endColumn} is exclusive. {@code label} is the
	 * Strata label of the obligation on this line, or null.
	 */
	public record StrataRange(int startLine, int startColumn, int endLine, int endColumn, String label) {

		static StrataRange fromJson(final JsonObject obj) {
			final JsonElement label = obj.get("label");
			return new StrataRange(obj.get("startLine").getAsInt(), obj.get("startColumn").getAsInt(),
					obj.get("endLine").getAsInt(), obj.get("endColumn").getAsInt(),
					label == null || label.isJsonNull() ? null : label.getAsString());
		}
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
		final NavigableMap<Integer, StrataRange> lines = new TreeMap<>();
		try {
			final JsonObject root =
					JsonParser.parseString(Files.readString(mapFile, StandardCharsets.UTF_8)).getAsJsonObject();
			for (final Entry<String, JsonElement> entry : root.entrySet()) {
				lines.put(Integer.parseInt(entry.getKey()), StrataRange.fromJson(entry.getValue().getAsJsonObject()));
			}
		} catch (final JsonParseException | IllegalStateException | NumberFormatException
				| UnsupportedOperationException | NullPointerException e) {
			throw new IOException("Malformed source map " + mapFile + ": " + e.getMessage(), e);
		}
		return new StrataSourceMap(strataFile, strataLineCount, lines);
	}

	/**
	 * @return a new location for the Strata range of the given Boogie line. A line without an entry gets the range of
	 *         the nearest line above it that has one, and the whole file if there is none.
	 */
	public ILocation getLocation(final int bplLine) {
		final Entry<Integer, StrataRange> entry = mBplLineToRange.floorEntry(bplLine);
		if (entry == null) {
			return getFileLocation();
		}
		return toLocation(mStrataFile, entry.getValue());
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
}
