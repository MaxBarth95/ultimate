/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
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

import java.util.Collection;
import java.util.HashSet;
import java.util.Set;
import java.util.stream.Collectors;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;

/**
 * The program is incorrect, since one of several checks is violated, but the verifier does not know which one. The
 * result has no location and no execution, so it names no check, and there is no violation witness for it. The checks
 * themselves are reported as not analyzed.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public class ViolationOfUnknownCheckResult extends AbstractResult {

	private final int mNumberOfChecks;
	private final Set<Spec> mCommonSpec;

	/**
	 * @param checks
	 *            the checks one of which is violated, null for a location without one
	 */
	public ViolationOfUnknownCheckResult(final String plugin, final Collection<Check> checks) {
		super(plugin);
		if (checks.isEmpty()) {
			throw new IllegalArgumentException("there is no check that could be violated");
		}
		mNumberOfChecks = checks.size();
		final Set<Set<Spec>> specs = new HashSet<>();
		checks.forEach(check -> specs.add(check == null ? Set.of() : check.getSpec()));
		mCommonSpec = specs.size() == 1 ? Set.copyOf(specs.iterator().next()) : Set.of();
	}

	/** @return what the violated check is about if all checks it could be are about the same, otherwise empty */
	public Set<Spec> getCommonSpec() {
		return mCommonSpec;
	}

	@Override
	public String getShortDescription() {
		// The messages of the checks themselves may name one of them, those of the specification do not.
		final String kind = mCommonSpec.isEmpty() ? ""
				: mCommonSpec.stream().map(Spec::getDefaultNegativeMessage).sorted()
						.collect(Collectors.joining(" and ", " (", ")"));
		return "some check is violated" + kind + ", but it is not known which of the " + mNumberOfChecks + " checks";
	}

	@Override
	public String getLongDescription() {
		return getShortDescription();
	}
}
