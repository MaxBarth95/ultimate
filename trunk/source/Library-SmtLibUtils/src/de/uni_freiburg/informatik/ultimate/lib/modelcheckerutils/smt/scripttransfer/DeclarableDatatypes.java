/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.logic.DataType;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;

/**
 * Datatypes declared together, with {@link Script#declareDatatype} or {@link Script#declareDatatypes}. Declaring them
 * in another script creates new {@link DataType}s and constructors there, with the sorts of that script.
 */
public final class DeclarableDatatypes implements ISmtDeclarable {

	private final DataType[] mDatatypes;
	private final DataType.Constructor[][] mConstructors;
	private final Sort[][] mSortParams;

	/**
	 * @param sortParams
	 *            the sort parameters of each datatype, null for a datatype without parameters
	 */
	public DeclarableDatatypes(final DataType[] datatypes, final DataType.Constructor[][] constructors,
			final Sort[][] sortParams) {
		assert datatypes.length > 0 && datatypes.length == constructors.length
				&& datatypes.length == sortParams.length;
		mDatatypes = datatypes.clone();
		mConstructors = constructors.clone();
		mSortParams = sortParams.clone();
	}

	@Override
	public void defineOrDeclare(final Script script) {
		final DataType[] datatypes = new DataType[mDatatypes.length];
		for (int i = 0; i < mDatatypes.length; i++) {
			datatypes[i] = script.datatype(mDatatypes[i].getName(), mSortParams[i] == null ? 0 : mSortParams[i].length);
		}
		final Sort[][] sortParams = new Sort[mDatatypes.length][];
		final DataType.Constructor[][] constructors = new DataType.Constructor[mDatatypes.length][];
		for (int i = 0; i < mDatatypes.length; i++) {
			final Map<Sort, Sort> params = new HashMap<>();
			if (mSortParams[i] != null) {
				sortParams[i] = script.sortVariables(
						Arrays.stream(mSortParams[i]).map(Sort::getName).toArray(String[]::new));
				for (int j = 0; j < mSortParams[i].length; j++) {
					params.put(mSortParams[i][j], sortParams[i][j]);
				}
			}
			constructors[i] = new DataType.Constructor[mConstructors[i].length];
			for (int j = 0; j < mConstructors[i].length; j++) {
				final DataType.Constructor constructor = mConstructors[i][j];
				final Sort[] argumentSorts = Arrays.stream(constructor.getArgumentSorts())
						.map(s -> transferSort(script, s, params)).toArray(Sort[]::new);
				constructors[i][j] =
						script.constructor(constructor.getName(), constructor.getSelectors(), argumentSorts);
			}
		}
		script.declareDatatypes(datatypes, constructors, sortParams);
	}

	/** The sort in the other script; the sort parameters of the datatype become those of the new datatype. */
	private static Sort transferSort(final Script script, final Sort sort, final Map<Sort, Sort> params) {
		final Sort param = params.get(sort);
		if (param != null) {
			return param;
		}
		final Sort[] arguments =
				Arrays.stream(sort.getArguments()).map(s -> transferSort(script, s, params)).toArray(Sort[]::new);
		return script.sort(sort.getName(), sort.getIndices(), arguments);
	}

	/** @return the sorts of the datatypes, applied to their sort parameters */
	public List<Sort> getSorts() {
		final List<Sort> result = new ArrayList<>();
		for (int i = 0; i < mDatatypes.length; i++) {
			result.add(mDatatypes[i].getSort(null, mSortParams[i] == null ? new Sort[0] : mSortParams[i]));
		}
		return result;
	}

	/** The names of all datatypes declared together. */
	public List<String> getNames() {
		return Arrays.stream(mDatatypes).map(DataType::getName).collect(Collectors.toList());
	}

	@Override
	public String getName() {
		// the history knows the declaration by the name of its first datatype
		return mDatatypes[0].getName();
	}

	@Override
	public String toString() {
		return "(declare-datatypes "
				+ Arrays.stream(mDatatypes).map(DataType::getName).collect(Collectors.joining(" ", "(", ")")) + ")";
	}
}
