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

import de.uni_freiburg.informatik.ultimate.core.lib.preferences.UltimatePreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.PreferenceType;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.UltimatePreferenceItem;

/**
 * The settings of the Strata CFG reader.
 */
public class StrataCfgPreferenceInitializer extends UltimatePreferenceInitializer {

	/**
	 * The Strata executable that translates a Strata Core program ({@code .core.st}) into the {@code cfg-smt} format,
	 * with its command {@code coreToCfg}. On the command line: {@code --stratacfg.path.to.strata.executable <path>}.
	 */
	public static final String LABEL_STRATA_EXECUTABLE = "Path to Strata executable";
	private static final String DEF_STRATA_EXECUTABLE = "";
	private static final String DESC_STRATA_EXECUTABLE = "The Strata executable with the command coreToCfg (for "
			+ "example strataLaurel), used to read .core.st files. A path, or a name to look up on the PATH. "
			+ "Not needed for .cfg.json files.";

	public StrataCfgPreferenceInitializer() {
		super(Activator.PLUGIN_ID, Activator.PLUGIN_NAME);
	}

	@Override
	protected UltimatePreferenceItem<?>[] initDefaultPreferences() {
		return new UltimatePreferenceItem<?>[] { new UltimatePreferenceItem<>(LABEL_STRATA_EXECUTABLE,
				DEF_STRATA_EXECUTABLE, DESC_STRATA_EXECUTABLE, PreferenceType.String, (String[]) null) };
	}
}
