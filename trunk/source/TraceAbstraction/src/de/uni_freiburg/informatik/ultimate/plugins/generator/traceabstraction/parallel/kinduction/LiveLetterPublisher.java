/*
 * Copyright (C) 2026 University of Freiburg
 * Copyright (C) 2026 LMU Munich
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 *
 * This file is part of the ULTIMATE TraceAbstraction plug-in.
 *
 * The ULTIMATE TraceAbstraction plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE TraceAbstraction plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE TraceAbstraction plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE TraceAbstraction plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE TraceAbstraction plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.kinduction;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicReference;

import de.uni_freiburg.informatik.ultimate.automata.nestedword.INestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingCallTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingInternalTransition;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.transitions.OutgoingReturnTransition;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.ILiveLetters;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.AbstractCegarLoop.AutomatonType;
import de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.parallel.TransferBetweenMainAndWorker;

/**
 * Tells the k-induction workers which letters the abstraction of the parallel CEGAR loop still uses, so that they can
 * shrink their transition systems, see {@code TransitionSystemShrinker}.
 * <p>
 * A refinement with an interpolant automaton only removes infeasible traces, and the dead-end removal after it only
 * removes states from which no error is reachable. So every feasible error path of the program stays in the
 * abstraction, and the letters that some transition of the abstraction uses include all of its letters. A refinement
 * with an error automaton removes a trace that is feasible (or, for an unknown trace check, may be), so once there has
 * been one, nothing is published any more: what k-induction got before still has every feasible error path.
 * <p>
 * Used by the main thread only, which publishes after each refinement; each k-induction worker reads its own
 * {@link ILiveLetters} on its own thread. The letters of a worker are copies of the main thread's, made when its
 * abstraction is transferred, so each subscription maps them.
 *
 * @param <L>
 *            letter type
 * @author Max Barth (max.barth@lmu.de)
 */
public final class LiveLetterPublisher<L> {

	private final ILogger mLogger;
	private final List<Subscription<L>> mSubscriptions = new ArrayList<>();
	/** Whether a refinement removed a trace that may be feasible, after which nothing is published. */
	private boolean mStopped;
	private int mVersion;
	/** How many letters the last publication had, -1 for none. */
	private int mLastSize = -1;

	public LiveLetterPublisher(final ILogger logger) {
		mLogger = logger;
	}

	/** What one k-induction worker reads. */
	private static final class Subscription<L> implements ILiveLetters<L> {
		/** Each letter of the main thread's abstraction by the worker's copy of it. */
		private final Map<L, L> mWorkerLetters;
		private final AtomicReference<LiveLetters<L>> mLatest = new AtomicReference<>();

		private Subscription(final Map<L, L> workerLetters) {
			mWorkerLetters = workerLetters;
		}

		@Override
		public LiveLetters<L> latest() {
			return mLatest.get();
		}

		private void publish(final int version, final Set<L> mainLetters) {
			final Set<L> letters = new HashSet<>();
			for (final L letter : mainLetters) {
				final L copy = mWorkerLetters.get(letter);
				if (copy == null) {
					throw new IllegalStateException("The letter " + letter
							+ " of the abstraction was never transferred to the k-induction worker");
				}
				letters.add(copy);
			}
			mLatest.set(new LiveLetters<>(version, Collections.unmodifiableSet(letters)));
		}
	}

	/**
	 * Subscribes a k-induction worker. To be called by the thread that transferred the abstraction, right after it.
	 *
	 * @param mainAlphabet
	 *            the alphabet of the main thread's abstraction
	 * @param transfer
	 *            what transferred the abstraction to the worker
	 * @return what the worker reads
	 */
	public ILiveLetters<L> subscribe(final VpAlphabet<L> mainAlphabet, final TransferBetweenMainAndWorker<L, ?> transfer) {
		final Map<L, L> workerLetters = new HashMap<>();
		for (final Set<L> letters : List.of(mainAlphabet.getInternalAlphabet(), mainAlphabet.getCallAlphabet(),
				mainAlphabet.getReturnAlphabet())) {
			// A letter that is in no reachable transition was not transferred, nor can it ever be live.
			letters.forEach(letter -> transfer.getTransferredLetter(letter).ifPresent(c -> workerLetters.put(letter, c)));
		}
		final Subscription<L> subscription = new Subscription<>(workerLetters);
		mSubscriptions.add(subscription);
		return subscription;
	}

	/**
	 * Publishes the letters of the abstraction after a refinement.
	 *
	 * @param abstraction
	 *            the abstraction after the refinement and its dead-end removal
	 * @param automatonType
	 *            what the refinement subtracted
	 * @param refinement
	 *            the number of the refinement, for the log
	 */
	public void publish(final INestedWordAutomaton<L, ?> abstraction, final AutomatonType automatonType,
			final int refinement) {
		if (mStopped) {
			return;
		}
		if (automatonType != AutomatonType.INTERPOLANT) {
			mStopped = true;
			mLogger.info("Main: refinement %d subtracted an %s automaton, which may remove a feasible error path, the "
					+ "k-induction transition system shrinks no more", refinement, automatonType);
			return;
		}
		final Set<L> live = liveLetters(abstraction);
		final int total = abstraction.getVpAlphabet().getInternalAlphabet().size()
				+ abstraction.getVpAlphabet().getCallAlphabet().size()
				+ abstraction.getVpAlphabet().getReturnAlphabet().size();
		mLogger.info("Main: %d of %d letter(s) live after refinement %d", live.size(), total, refinement);
		// The abstraction only ever loses letters, so an unchanged size is an unchanged set.
		if (live.size() == mLastSize) {
			return;
		}
		mLastSize = live.size();
		mVersion++;
		for (final Subscription<L> subscription : mSubscriptions) {
			subscription.publish(mVersion, live);
		}
	}

	/** @return the letters of all transitions of {@code abstraction} */
	private static <L, S> Set<L> liveLetters(final INestedWordAutomaton<L, S> abstraction) {
		final Set<L> result = new HashSet<>();
		for (final S state : abstraction.getStates()) {
			for (final OutgoingInternalTransition<L, S> t : abstraction.internalSuccessors(state)) {
				result.add(t.getLetter());
			}
			for (final OutgoingCallTransition<L, S> t : abstraction.callSuccessors(state)) {
				result.add(t.getLetter());
			}
			for (final OutgoingReturnTransition<L, S> t : abstraction.returnSuccessors(state)) {
				result.add(t.getLetter());
			}
		}
		return result;
	}
}
