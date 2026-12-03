/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE KInduction Library.
 *
 * The ULTIMATE KInduction Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE KInduction Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE KInduction Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE KInduction Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE KInduction Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.Pair;

/**
 * The steps of a {@link PcTransitionSystem} as one {@link UnmodifiableTransFormula} per pair of pc values: all paths of
 * a step from the first pc value to the second, composed. Over term variables, with no variable inside the step but the
 * auxiliary ones of the composition, which is what quantifier elimination can handle; see
 * {@link PcTransitionSystem#composeSteps}.
 * <p>
 * Composes lazily: only the pairs that are asked for, each once. The script must not be locked while a pair is composed,
 * since composing takes the lock itself.
 *
 * @param <N>
 *            node type of the cut graphs
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class PcStepComposer<N> {

	private final ILogger mLogger;
	private final IUltimateServiceProvider mServices;
	private final ManagedScript mMgdScript;
	private final PathFormulaComposer<N> mComposer;
	// pc value -> the sources a step from it starts at
	private final Map<Integer, List<N>> mSourcesOfPc;
	// pc value -> the nodes a step into it may end at
	private final Map<Integer, List<N>> mNodesOfTarget;
	// pc value -> the pc values with a step into it, without the stutter of FINAL
	private final Map<Integer, Set<Integer>> mPredecessors = new HashMap<>();
	// (from, to) -> the composed step, empty if there is no path
	private final Map<List<Integer>, Optional<UnmodifiableTransFormula>> mCache = new HashMap<>();

	/**
	 * @param edges
	 *            every node of the cut graphs with its outgoing edges, each node before its successors
	 * @param sources
	 *            every source with the pc value a step from it starts with
	 * @param nodesOfTarget
	 *            for each pc value, the nodes at which a step into it may end
	 * @param stepPairs
	 *            every pair of pc values with a step from the first to the second
	 */
	PcStepComposer(final IUltimateServiceProvider services, final ILogger logger, final ManagedScript mgdScript,
			final Map<N, List<Pair<UnmodifiableTransFormula, N>>> edges, final List<Pair<Integer, N>> sources,
			final Map<Integer, List<N>> nodesOfTarget, final Set<List<Integer>> stepPairs) {
		mLogger = logger;
		mServices = services;
		mMgdScript = mgdScript;
		mComposer = new PathFormulaComposer<>(services, logger, mgdScript, edges);
		mSourcesOfPc = new LinkedHashMap<>();
		for (final Pair<Integer, N> source : sources) {
			mSourcesOfPc.computeIfAbsent(source.getFirst(), x -> new ArrayList<>()).add(source.getSecond());
		}
		mNodesOfTarget = nodesOfTarget;
		for (final List<Integer> pair : stepPairs) {
			mPredecessors.computeIfAbsent(pair.get(1), x -> new LinkedHashSet<>()).add(pair.get(0));
		}
	}

	/**
	 * @return the pc values with a step into {@code toPc}, without the stutter of {@link PcTransitionSystem#FINAL}
	 */
	public Set<Integer> predecessors(final int toPc) {
		return Collections.unmodifiableSet(mPredecessors.getOrDefault(toPc, Collections.emptySet()));
	}

	/**
	 * @return all paths of a step from {@code fromPc} to {@code toPc}, composed into one formula, or {@code null} if
	 *         there is no such step. The formula has the usual in- and outVars: a variable that it does not assign
	 *         keeps its value, see {@link PcTransitionSystem#assignedVars}.
	 */
	public UnmodifiableTransFormula between(final int fromPc, final int toPc) {
		final List<Integer> key = List.of(fromPc, toPc);
		final Optional<UnmodifiableTransFormula> cached = mCache.get(key);
		if (cached != null) {
			return cached.orElse(null);
		}
		final List<UnmodifiableTransFormula> alternatives = new ArrayList<>();
		for (final N source : mSourcesOfPc.getOrDefault(fromPc, Collections.emptyList())) {
			final UnmodifiableTransFormula fromSource = fromSource(source, toPc);
			if (fromSource != null) {
				alternatives.add(fromSource);
			}
		}
		final UnmodifiableTransFormula result =
				LoopTreeFormulaBuilder.combineAlternatives(mLogger, mServices, mMgdScript, alternatives);
		mCache.put(key, Optional.ofNullable(result));
		return result;
	}

	/**
	 * @return all paths from the source {@code source} that end in {@code toPc}, composed into one formula, or
	 *         {@code null} if there is none. Not cached.
	 */
	UnmodifiableTransFormula fromSource(final N source, final int toPc) {
		final List<UnmodifiableTransFormula> alternatives = new ArrayList<>();
		for (final N node : mNodesOfTarget.getOrDefault(toPc, Collections.emptyList())) {
			final UnmodifiableTransFormula paths = mComposer.pathsBetween(source, node);
			if (paths != null) {
				alternatives.add(paths);
			}
		}
		return LoopTreeFormulaBuilder.combineAlternatives(mLogger, mServices, mMgdScript, alternatives);
	}

	/** @return every pc value a step into which is known, in the order of the system */
	Set<Integer> targetPcs() {
		return Collections.unmodifiableSet(mNodesOfTarget.keySet());
	}
}
