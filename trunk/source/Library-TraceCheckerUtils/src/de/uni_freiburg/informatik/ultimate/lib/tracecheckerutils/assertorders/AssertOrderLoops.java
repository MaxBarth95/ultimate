/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE TraceCheckerUtils Library.
 *
 * The ULTIMATE TraceCheckerUtils Library is free software: you can redistribute it and/or modify it under the
 * terms of the GNU Lesser General Public License as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * The ULTIMATE TraceCheckerUtils Library is distributed in the hope that it will be useful, but WITHOUT ANY
 * WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License along with the
 * ULTIMATE TraceCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7: If you modify the ULTIMATE TraceCheckerUtils Library,
 * or any covered work, by linking or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the licensors of the
 * ULTIMATE TraceCheckerUtils Library grant you additional permission to convey the resulting work.
 */

package de.uni_freiburg.informatik.ultimate.lib.tracecheckerutils.assertorders;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWord;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IIcfgTransition;

/**
 * Loop heads, loop runs and exit edges of an unrolled trace, found from repeated source locations only (the loop
 * depth of the control configurations is not used). Shared by {@link AssertOrderGuardsLast},
 * {@link AssertOrderGrowingSuffix} and {@link AssertOrderLoopByLoop}.
 *
 * <ul>
 * <li>A source location H that occurs more than once is a <i>loop head</i> if every location between its first two
 * occurrences occurs in the trace for the first time after H (H is entered before its loop body). This excludes body
 * locations of a loop whose head is visited between two of their occurrences. Recursion is handled the same way
 * (procedure entry and final locations become heads).</li>
 * <li>The occurrences of a head H form <i>runs</i>: two consecutive occurrences belong to the same run unless a
 * location that occurs for the first time before H (a location of an outer loop) lies between them. Only runs with at
 * least two occurrences are kept.</li>
 * <li>The last occurrence of a run is its <i>exit edge</i>: the loop exit, or the guard of a last partial iteration
 * that ends in the error.</li>
 * </ul>
 *
 * Locations are compared by their printed name, the same way as in the trace descriptions for the assertion order
 * oracles, so that the Java orders and their Python prototypes see the same loop structure.
 */
public final class AssertOrderLoops {

	/**
	 * A loop run: the head location and its consecutive occurrences (positions, ascending, at least two).
	 */
	public record Run(String head, List<Integer> occurrences) {
		public int first() {
			return occurrences.get(0);
		}

		public int last() {
			return occurrences.get(occurrences.size() - 1);
		}
	}

	private final int mLength;
	private final List<String> mHeads;
	private final List<Run> mRuns;
	private final Set<Integer> mExits;
	private final List<Integer> mHeadOccurrences;

	/**
	 * @param sources
	 *            the source location (printed) of every trace position; null for letters without a location
	 */
	public AssertOrderLoops(final List<String> sources) {
		mLength = sources.size();
		final Map<String, Integer> first = new HashMap<>();
		final Map<String, List<Integer>> occ = new LinkedHashMap<>();
		for (int i = 0; i < sources.size(); i++) {
			final String loc = sources.get(i);
			first.putIfAbsent(loc, i);
			occ.computeIfAbsent(loc, x -> new ArrayList<>()).add(i);
		}
		final List<String> heads = new ArrayList<>();
		for (final Map.Entry<String, List<Integer>> entry : occ.entrySet()) {
			final List<Integer> ps = entry.getValue();
			if (ps.size() < 2) {
				continue;
			}
			final int firstOfLoc = first.get(entry.getKey());
			boolean isHead = true;
			for (int j = ps.get(0) + 1; j < ps.get(1); j++) {
				if (first.get(sources.get(j)) < firstOfLoc) {
					isHead = false;
					break;
				}
			}
			if (isHead) {
				heads.add(entry.getKey());
			}
		}
		final List<Run> runs = new ArrayList<>();
		for (final String head : heads) {
			final List<Integer> ps = occ.get(head);
			final int firstOfHead = first.get(head);
			List<Integer> run = new ArrayList<>();
			run.add(ps.get(0));
			for (int k = 1; k < ps.size(); k++) {
				final int a = ps.get(k - 1);
				final int b = ps.get(k);
				boolean outer = false;
				for (int j = a + 1; j < b; j++) {
					if (first.get(sources.get(j)) < firstOfHead) {
						outer = true;
						break;
					}
				}
				if (outer) {
					addRun(runs, head, run);
					run = new ArrayList<>();
				}
				run.add(b);
			}
			addRun(runs, head, run);
		}
		mHeads = Collections.unmodifiableList(heads);
		mRuns = Collections.unmodifiableList(runs);
		final Set<Integer> exits = new HashSet<>();
		final TreeSet<Integer> headOccurrences = new TreeSet<>();
		for (final Run run : runs) {
			exits.add(run.last());
			headOccurrences.addAll(run.occurrences());
		}
		mExits = Collections.unmodifiableSet(exits);
		mHeadOccurrences = List.copyOf(headOccurrences);
	}

	private static void addRun(final List<Run> runs, final String head, final List<Integer> run) {
		if (run.size() > 1) {
			runs.add(new Run(head, List.copyOf(run)));
		}
	}

	/**
	 * The loop structure of the given trace.
	 */
	public static AssertOrderLoops of(final NestedWord<?> trace) {
		final List<String> sources = new ArrayList<>(trace.length());
		for (int i = 0; i < trace.length(); i++) {
			sources.add(getSourceName(trace.getSymbol(i)));
		}
		return new AssertOrderLoops(sources);
	}

	/**
	 * The printed source location of a letter (as in the trace descriptions for the oracles), or null.
	 */
	public static String getSourceName(final Object letter) {
		if (letter instanceof final IIcfgTransition<?> transition && transition.getSource() != null) {
			return transition.getSource().toString();
		}
		return null;
	}

	public int length() {
		return mLength;
	}

	/**
	 * @return the loop heads, in the order of their first occurrence
	 */
	public List<String> getHeads() {
		return mHeads;
	}

	public List<Run> getRuns() {
		return mRuns;
	}

	/**
	 * @return the exit edges, i.e., the last occurrence of every run
	 */
	public Set<Integer> getExits() {
		return mExits;
	}

	/**
	 * @return all occurrences of loop heads in some run, ascending
	 */
	public List<Integer> getHeadOccurrences() {
		return mHeadOccurrences;
	}

	/**
	 * @return true iff the position lies in some loop run before the run's exit edge
	 */
	public boolean isInside(final int pos) {
		for (final Run run : mRuns) {
			if (run.first() <= pos && pos < run.last()) {
				return true;
			}
		}
		return false;
	}

	/**
	 * @return the maximal spans [start, end] (end = exit edge, inclusive) of loop runs, ascending, with nested and
	 *         overlapping runs merged; every element is an array {start, end}
	 */
	public List<int[]> getTopSpans() {
		final List<int[]> spans = new ArrayList<>();
		for (final Run run : mRuns) {
			spans.add(new int[] { run.first(), run.last() });
		}
		spans.sort((x, y) -> x[0] != y[0] ? Integer.compare(x[0], y[0]) : Integer.compare(x[1], y[1]));
		final List<int[]> merged = new ArrayList<>();
		for (final int[] span : spans) {
			if (!merged.isEmpty() && span[0] <= merged.get(merged.size() - 1)[1]) {
				final int[] last = merged.get(merged.size() - 1);
				last[1] = Math.max(last[1], span[1]);
			} else {
				merged.add(new int[] { span[0], span[1] });
			}
		}
		return merged;
	}
}
