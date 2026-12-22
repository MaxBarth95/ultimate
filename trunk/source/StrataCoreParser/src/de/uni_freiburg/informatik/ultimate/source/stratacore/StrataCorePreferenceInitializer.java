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

import de.uni_freiburg.informatik.ultimate.core.lib.preferences.UltimatePreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.PreferenceType;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.UltimatePreferenceItem;

/**
 * Preferences of the Strata Core parser.
 */
public class StrataCorePreferenceInitializer extends UltimatePreferenceInitializer {

	public static final String LABEL_EXPORTER_PATH = "Strata to Boogie exporter";
	public static final String DEF_EXPORTER_PATH = "strataToBoogie";
	private static final String DESC_EXPORTER_PATH =
			"Path of the strataToBoogie executable. A name without a directory is looked up on the PATH.";

	public static final String LABEL_KEEP_BOOGIE = "Keep generated Boogie file";
	private static final boolean DEF_KEEP_BOOGIE = false;
	private static final String DESC_KEEP_BOOGIE = "Write the generated Boogie program and its source map next to "
			+ "the input file (<input>.bpl, <input>.bpl.map.json) instead of a temporary directory that is deleted "
			+ "after parsing.";

	public static final String LABEL_OVERAPPROXIMATE = "Over-approximate unsupported constructs";
	private static final boolean DEF_OVERAPPROXIMATE = true;
	private static final String DESC_OVERAPPROXIMATE = "Instead of rejecting them, over-approximate strings, `rec` "
			+ "functions applied to non-ground arguments, and axioms with datatype quantifiers. A proof stays sound; a "
			+ "counterexample that could depend on an over-approximation is reported as unknown "
			+ "(docs/strata-frontend/OVERAPPROX.md).";

	public static final String LABEL_DATATYPE_AXIOMS = "Datatype quantifiers in axioms";
	private static final StrataOverapproximator.DatatypeAxioms DEF_DATATYPE_AXIOMS =
			StrataOverapproximator.DatatypeAxioms.DROP;
	private static final String DESC_DATATYPE_AXIOMS = "With over-approximation on: drop or keep an axiom whose "
			+ "datatype quantifier needs a witness that the datatype facts do not give. Either way no counterexample "
			+ "is reported as a violation.";

	public static final String LABEL_CUT_LOOPS = "Cut loops at their invariants";
	private static final boolean DEF_CUT_LOOPS = false;
	private static final String DESC_CUT_LOOPS = "Verify each loop that has an invariant as Strata does: check the "
			+ "invariant on entry and after one iteration from an arbitrary state that satisfies it, instead of "
			+ "executing the loop. A counterexample through such a cut is reported as unknown "
			+ "(docs/strata-frontend/LOOP-INVARIANTS.md).";

	public StrataCorePreferenceInitializer() {
		super(Activator.PLUGIN_ID, Activator.PLUGIN_NAME);
	}

	@Override
	protected UltimatePreferenceItem<?>[] initDefaultPreferences() {
		return new UltimatePreferenceItem<?>[] {
				new UltimatePreferenceItem<>(LABEL_EXPORTER_PATH, DEF_EXPORTER_PATH, DESC_EXPORTER_PATH,
						PreferenceType.String),
				new UltimatePreferenceItem<>(LABEL_KEEP_BOOGIE, DEF_KEEP_BOOGIE, DESC_KEEP_BOOGIE,
						PreferenceType.Boolean),
				new UltimatePreferenceItem<>(LABEL_OVERAPPROXIMATE, DEF_OVERAPPROXIMATE, DESC_OVERAPPROXIMATE,
						PreferenceType.Boolean),
				new UltimatePreferenceItem<>(LABEL_DATATYPE_AXIOMS, DEF_DATATYPE_AXIOMS, DESC_DATATYPE_AXIOMS,
						PreferenceType.Combo, StrataOverapproximator.DatatypeAxioms.values()),
				new UltimatePreferenceItem<>(LABEL_CUT_LOOPS, DEF_CUT_LOOPS, DESC_CUT_LOOPS, PreferenceType.Boolean), };
	}
}
