/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE SMTSolverBridge.
 *
 * The ULTIMATE SMTSolverBridge is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE SMTSolverBridge is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE SMTSolverBridge. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE SMTSolverBridge, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE SMTSolverBridge grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.smtsolver.external;

import java.io.IOException;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;

/**
 * A {@link Scriptor} whose solver has died, as when the toolchain timeout kills it: a push or pop that fails must not
 * change the levels of the script, so that the scripts wrapping it (which count a push or pop only if it returns) stay
 * in step with it. Before, a failed pop was counted by the {@link Scriptor} but not by its wrappers, and the next pop
 * of all levels a wrapper had counted (UndoableWrapperScript.restore after a timeout) failed with "Not enough levels on
 * assertion stack" instead of the ToolchainCanceledException of the timeout.
 */
public class ScriptorDeadSolverTest {

	private IUltimateServiceProvider mServices;
	private Scriptor mScript;

	@Before
	public void setUp() throws IOException {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mScript = new Scriptor("z3 SMTLIB2_COMPLIANT=true -smt2 -in", mServices.getLoggingService().getLogger(getClass()),
				mServices, "z3", null);
		mScript.setLogic(Logics.ALL);
		mScript.push(1);
		mScript.push(1);
		// the solver ends, as when the toolchain timeout kills it
		mScript.exit();
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	/**
	 * After the timeout, every interaction with the dead solver ends in a {@link ToolchainCanceledException}, also the
	 * pop of all levels that follows a failed pop.
	 */
	@Test
	public void popAfterTimeout() {
		mServices.getProgressMonitorService().setDeadline(System.currentTimeMillis() - 1);
		Assert.assertThrows(ToolchainCanceledException.class, () -> mScript.pop(1));
		Assert.assertThrows(ToolchainCanceledException.class, () -> mScript.pop(2));
	}

	/**
	 * Without a timeout, a dead solver is an error of the solver, also on the pop of all levels after a failed pop.
	 */
	@Test
	public void popAfterSolverDied() {
		Assert.assertThrows(SMTLIBException.class, () -> mScript.pop(1));
		final SMTLIBException second = Assert.assertThrows(SMTLIBException.class, () -> mScript.pop(2));
		Assert.assertTrue(second.getMessage(), second.getMessage().contains("Connection to SMT solver broken"));
	}

	/**
	 * A failed push is not counted either: popping the two levels that were pushed reaches the solver.
	 */
	@Test
	public void pushAfterSolverDied() {
		Assert.assertThrows(SMTLIBException.class, () -> mScript.push(1));
		final SMTLIBException pop = Assert.assertThrows(SMTLIBException.class, () -> mScript.pop(3));
		Assert.assertEquals("Not enough levels on assertion stack", pop.getMessage());
	}
}
