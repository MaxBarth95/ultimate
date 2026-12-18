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

import java.util.ArrayDeque;
import java.util.Collections;
import java.util.Deque;
import java.util.IdentityHashMap;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.boogie.ast.BoogieASTNode;
import de.uni_freiburg.informatik.ultimate.boogie.ast.EnsuresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.ModifiesSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.RequiresSpecification;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;

/**
 * Replaces the location of every node of a Boogie AST that was parsed from the output of strataToBoogie by the
 * location of the Strata construct it was generated from. Other annotations, in particular the {@code Check}s that the
 * Boogie parser attached, are kept.
 */
public final class StrataLocationRelocator {

	private StrataLocationRelocator() {
		// utility class
	}

	/**
	 * Relocates all nodes reachable from {@code unit}.
	 */
	public static void relocate(final Unit unit, final StrataSourceMap map) {
		final Set<BoogieASTNode> seen = Collections.newSetFromMap(new IdentityHashMap<>());
		final Deque<NodeWithParentLocation> worklist = new ArrayDeque<>();
		worklist.push(new NodeWithParentLocation(unit, map.getFileLocation()));
		while (!worklist.isEmpty()) {
			final NodeWithParentLocation current = worklist.pop();
			final BoogieASTNode node = current.node();
			if (!seen.add(node)) {
				continue;
			}
			final ILocation newLocation = getNewLocation(node, current.parentLocation(), map);
			newLocation.annotate(node);
			for (final BoogieASTNode child : node.getOutgoingNodes()) {
				if (child != null) {
					worklist.push(new NodeWithParentLocation(child, newLocation));
				}
			}
		}
	}

	private static ILocation getNewLocation(final BoogieASTNode node, final ILocation parentLocation,
			final StrataSourceMap map) {
		if (node instanceof Unit) {
			return map.getFileLocation();
		}
		final ILocation bplLocation = node.getLocation();
		if (bplLocation == null) {
			return parentLocation;
		}
		return map.getLocation(getBplLine(node, bplLocation));
	}

	/**
	 * The Boogie parser starts the location of a {@code requires}, {@code ensures} or {@code modifies} clause at its
	 * optional {@code free} keyword. If the keyword is absent, that position is the end of the previous symbol, i.e.,
	 * the procedure header or the previous clause. strataToBoogie writes every clause on a line of its own, so the
	 * line of the clause's final semicolon (the end line of the location) identifies the clause.
	 */
	private static int getBplLine(final BoogieASTNode node, final ILocation bplLocation) {
		if (node instanceof RequiresSpecification || node instanceof EnsuresSpecification
				|| node instanceof ModifiesSpecification) {
			return bplLocation.getEndLine();
		}
		return bplLocation.getStartLine();
	}

	private record NodeWithParentLocation(BoogieASTNode node, ILocation parentLocation) {
	}
}
