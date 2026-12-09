/*
 * Copyright (C) 2026 University of Freiburg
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
package de.uni_freiburg.informatik.ultimate.plugins.generator.traceabstraction.multiprocessed;

import java.util.function.Supplier;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IInternalAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.hoaretriple.IncrementalHoareTripleChecker;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.IPredicate;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.IncrementalPlicationChecker.Validity;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.WrapperScript;

/**
 * A timeout can hit the solver while the {@link IncrementalHoareTripleChecker} pushes a scope (a TA session saw this in
 * the difference of a job, UltimateCloud Phase 7). The checker must then neither pop a scope that was never pushed
 * when its lock is released (that threw an {@link ArrayIndexOutOfBoundsException} that replaced the timeout) nor keep
 * the lock, and it must answer later checks as before.
 */
public class HoareTripleCheckerCancelTest {

	/** Throws a {@link ToolchainCanceledException} instead of the n-th push after {@link #failOnPush(int)}. */
	private static final class FailingPushScript extends WrapperScript {
		private int mPushesUntilFailure;
		private int mPushes;

		FailingPushScript(final Script script) {
			super(script);
		}

		void failOnPush(final int n) {
			mPushesUntilFailure = n;
		}

		int countPushes() {
			final int pushes = mPushes;
			mPushes = 0;
			return pushes;
		}

		@Override
		public void push(final int levels) {
			if (mPushesUntilFailure > 0 && --mPushesUntilFailure == 0) {
				throw new ToolchainCanceledException(getClass(), "push during a test");
			}
			mPushes++;
			super.push(levels);
		}
	}

	private TestProgram mProgram;
	private FailingPushScript mSolver;

	@Before
	public void setUp() {
		mProgram = new TestProgram(script -> {
			mSolver = new FailingPushScript(script);
			return mSolver;
		});
	}

	@After
	public void tearDown() {
		mProgram.mScript.exit();
	}

	@Test
	public void failedPushOfAnInternalCheckLeavesTheCheckerUsable() {
		final IPredicate pre = mProgram.formula("(> x 1)");
		final IPredicate post = mProgram.formula("(> x 0)");
		final IInternalAction act = (IInternalAction) mProgram.mInc;
		checkEveryPush(() -> newChecker().checkInternal(pre, act, post), 3);
	}

	@Test
	public void failedPushOfAReturnCheckLeavesTheCheckerUsable() {
		final IPredicate pre = mProgram.formula("(> x 1)");
		final IPredicate hier = mProgram.formula("(> x 2)");
		final IPredicate post = mProgram.formula("(> x 0)");
		checkEveryPush(() -> newChecker().checkReturn(pre, hier, mProgram.mReturn, post), 4);
	}

	private IncrementalHoareTripleChecker mChecker;

	private IncrementalHoareTripleChecker newChecker() {
		if (mChecker == null) {
			mChecker = new IncrementalHoareTripleChecker(mProgram.mIcfg.getCfgSmtToolkit(), false);
		}
		return mChecker;
	}

	/** Fails each of the check's pushes once; after each failure, releasing the lock and the next check work. */
	private void checkEveryPush(final Supplier<Validity> check, final int pushes) {
		final Validity expected = check.get();
		mChecker.releaseLock();
		Assert.assertEquals("pushes of one check", pushes, mSolver.countPushes());
		for (int n = 1; n <= pushes; n++) {
			mSolver.failOnPush(n);
			Assert.assertThrows("push " + n, ToolchainCanceledException.class, check::get);
			mChecker.releaseLock();
			Assert.assertFalse("push " + n + ": the script stays locked", mProgram.mMgdScript.isLocked());
			mSolver.countPushes();
			Assert.assertEquals("push " + n + ": the next check", expected, check.get());
			mChecker.releaseLock();
			Assert.assertEquals("push " + n + ": pushes of the next check", pushes, mSolver.countPushes());
		}
	}
}
