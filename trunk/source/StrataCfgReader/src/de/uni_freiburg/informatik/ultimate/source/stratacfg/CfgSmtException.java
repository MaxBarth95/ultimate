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

import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;

/**
 * A {@code cfg-smt} file that is malformed or uses something this reader does not support.
 */
public class CfgSmtException extends Exception {

	private static final long serialVersionUID = 1L;

	/** Whether the file is malformed or only not supported. */
	public enum Kind {
		SYNTAX, UNSUPPORTED
	}

	private final Kind mKind;
	private final transient ILocation mLocation;

	public CfgSmtException(final Kind kind, final ILocation location, final String message) {
		super(message);
		mKind = kind;
		mLocation = location;
	}

	public CfgSmtException(final Kind kind, final ILocation location, final String message, final Throwable cause) {
		super(message, cause);
		mKind = kind;
		mLocation = location;
	}

	public Kind getKind() {
		return mKind;
	}

	public ILocation getLocation() {
		return mLocation;
	}
}
