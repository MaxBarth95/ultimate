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

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.DefaultLocation;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.MergedLocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.IAnnotations;

/**
 * A source range of a {@code cfg-smt} file. Unlike {@link DefaultLocation}, it can be merged with another location,
 * as block encoding does when it composes edges.
 */
public class CfgSmtLocation extends DefaultLocation {

	private static final long serialVersionUID = 1L;

	public CfgSmtLocation(final String fileName, final int startLine, final int endLine, final int startColumn,
			final int endColumn) {
		super(fileName, startLine, endLine, startColumn, endColumn);
	}

	/** A location that names only the file. */
	public CfgSmtLocation(final String fileName) {
		this(fileName, -1, -1, -1, -1);
	}

	@Override
	public IAnnotations merge(final IAnnotations other) {
		if (other == null || other == this) {
			return this;
		}
		if (other instanceof ILocation) {
			return MergedLocation.mergeToMergeLocation(this, (ILocation) other);
		}
		return super.merge(other);
	}
}
