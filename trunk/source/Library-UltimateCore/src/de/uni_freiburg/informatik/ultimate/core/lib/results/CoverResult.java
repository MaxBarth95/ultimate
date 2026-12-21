/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE Core.
 *
 * The ULTIMATE Core is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE Core is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE Core. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE Core, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE Core grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.core.lib.results;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;

/**
 * The verdict of a cover location ({@link Spec#COVER}): whether some execution reaches it. A reached cover location
 * holds, an unreachable one is violated, the other way round from an error location. That a cover location is
 * reachable only through an overapproximation, or that a tool could not decide, is an {@link UnprovableResult} or a
 * timeout instead.
 *
 * @param <ELEM>
 *            Type of node of the ultimate model at which this result was obtained.
 */
public class CoverResult<ELEM extends IElement> extends AbstractResultAtElement<ELEM> implements IResultWithCheck {
	private final Check mCheck;
	private final boolean mReached;

	/**
	 * @param reached
	 *            whether some execution reaches the cover location {@code position}
	 */
	public CoverResult(final String plugin, final ELEM position, final boolean reached) {
		super(position, plugin);
		mCheck = Check.getAnnotation(position);
		mReached = reached;
	}

	/** Whether some execution reaches the cover location, that is, whether the cover holds. */
	public boolean isReached() {
		return mReached;
	}

	@Override
	public String getShortDescription() {
		if (mCheck == null) {
			return mReached ? Spec.COVER.getDefaultPositiveMessage() : Spec.COVER.getDefaultNegativeMessage();
		}
		return mReached ? mCheck.getPositiveMessage() : mCheck.getNegativeMessage();
	}

	@Override
	public String getLongDescription() {
		return mReached ? "Some program execution reaches this location: " + getShortDescription()
				: "No program execution reaches this location: " + getShortDescription();
	}

	@Override
	public Check getCheckedSpecification() {
		return mCheck;
	}
}
