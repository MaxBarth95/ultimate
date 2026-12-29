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
package de.uni_freiburg.informatik.ultimate.lib.kinduction;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryServices;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.lib.models.BasePayloadContainer;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.DefaultLocation;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.KInductionQuery.Kind;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.CallNode;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.ErrorMarker;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.IndexedConstantVars;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.ConcurrencyInformation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.DefaultIcfgSymbolTable;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.ModifiableGlobalsTable;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.SmtFunctionsAndAxioms;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IInternalAction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdgeFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.StringDebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormulaBuilder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramNonOldVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramVarUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.SmtParserUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.SPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.logic.WrapperScript;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;
import de.uni_freiburg.informatik.ultimate.util.datastructures.SerialProvider;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * Tests that {@link KInduction} never guesses which error state is reachable, with solvers that cannot give some of the
 * values of a model.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public class KInductionErrorStateTest {

	private static final String PROCEDURE = "proc";
	private static final String MARKER = "ki_error";

	private IUltimateServiceProvider mServices;
	private ILogger mLogger;
	private UnreadableValuesScript mScript;
	private ManagedScript mMgdScript;
	private CfgSmtToolkit mCsToolkit;
	private DefaultIcfgSymbolTable mSymbolTable;
	private IProgramNonOldVar mX;

	private NestedWordAutomaton<Letter, State> mAutomaton;
	private final List<Letter> mLetters = new ArrayList<>();
	private final List<Runnable> mTransitions = new ArrayList<>();
	private final Map<String, State> mStates = new HashMap<>();
	private final Filter mFilter = new Filter();

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.INFO);
		mLogger = mServices.getLoggingService().getLogger(KInductionErrorStateTest.class);
		startSolver();
	}

	private void startSolver() {
		mScript = new UnreadableValuesScript(new HistoryRecordingScript(UltimateMocks.createZ3Script(LogLevel.INFO)));
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		mSymbolTable = new DefaultIcfgSymbolTable();
		mX = ProgramVarUtils.constructGlobalProgramVarPair("x", SmtSortUtils.getIntSort(mScript), mMgdScript, null);
		mSymbolTable.add(mX);
		final HashRelation<String, IProgramNonOldVar> modifiable = new HashRelation<>();
		modifiable.addPair(PROCEDURE, mX);
		mCsToolkit = new CfgSmtToolkit(new ModifiableGlobalsTable(modifiable), mMgdScript, mSymbolTable,
				Set.of(PROCEDURE), Collections.emptyMap(), Collections.emptyMap(),
				new IcfgEdgeFactory(new SerialProvider()),
				new ConcurrencyInformation(Collections.emptyMap(), Collections.emptyMap(), Collections.emptySet()),
				new SmtFunctionsAndAxioms(mMgdScript));
		mLetters.clear();
		mTransitions.clear();
		mStates.clear();
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	// ------------------------------------------------------------------------------------------------------------
	// Which error state
	// ------------------------------------------------------------------------------------------------------------

	@Test
	public void reachableErrorIsFirst() throws AutomataLibraryException {
		assertViolation(twoErrors("(> x 0)", "(and (> x 0) (< x 0))"), "e1", KInductionWaypoints.Level.FULL);
	}

	@Test
	public void reachableErrorIsSecond() throws AutomataLibraryException {
		assertViolation(twoErrors("(and (> x 0) (< x 0))", "(> x 0)"), "e2", KInductionWaypoints.Level.FULL);
	}

	@Test
	public void unreadableFormulasDoNotChangeTheErrorState() throws AutomataLibraryException {
		mScript.mFail = term -> !isConstant(term);
		assertViolation(twoErrors("(and (> x 0) (< x 0))", "(> x 0)"), "e2", KInductionWaypoints.Level.TARGET_ONLY);
	}

	@Test
	public void quantifiedValuesDoNotChangeTheErrorState() throws AutomataLibraryException {
		mScript.mQuantifier = term -> !isConstant(term);
		assertViolation(twoErrors("(and (> x 0) (< x 0))", "(> x 0)"), "e2", KInductionWaypoints.Level.TARGET_ONLY);
		assertViolationAgain(() -> {
			mScript.mQuantifier = term -> !isConstant(term);
			return twoErrors("(> x 0)", "(and (> x 0) (< x 0))");
		}, "e1");
	}

	@Test
	public void unreadablePcDoesNotChangeTheErrorState() throws AutomataLibraryException {
		mScript.mFail = term -> !isMarker(term);
		assertViolation(twoErrors("(and (> x 0) (< x 0))", "(> x 0)"), "e2", KInductionWaypoints.Level.TARGET_ONLY);
	}

	@Test
	public void errorInTheSecondStep() throws AutomataLibraryException {
		assertViolation(loop("(= x 1)", "(= x (- 5))"), "e1", KInductionWaypoints.Level.FULL);
		assertViolationAgain(() -> loop("(= x (- 5))", "(= x 1)"), "e2");
	}

	@Test
	public void lettersWithSeveralLocationsAreNoTarget() throws AutomataLibraryException {
		mScript.mFail = term -> !isConstant(term);
		final KInduction<Letter, State> ki = run(() -> {
			edge("init", "e1", "(> x 0)", 1);
			edge("init", "e1", "(< x 0)", 2);
			edge("init", "e2", "(and (> x 0) (< x 0))", 3);
		}, "e1", "e2");
		Assert.assertFalse(ki.isSafe());
		Assert.assertFalse(ki.isViolatedCheckUnknown());
		Assert.assertEquals("e1", ki.getWaypoints().getErrorState().mName);
		Assert.assertEquals(KInductionWaypoints.Level.EMPTY, ki.getWaypoints().getLevel());
		Assert.assertNull(ki.getWaypoints().getTargetLetter());
		Assert.assertTrue(ki.getWaypoints().getLetters().isEmpty());
	}

	@Test
	public void unreadableMarkerNamesNoErrorState() throws AutomataLibraryException {
		mScript.mFail = KInductionErrorStateTest::isMarker;
		final KInduction<Letter, State> ki = twoErrors("(> x 0)", "(and (> x 0) (< x 0))");
		Assert.assertFalse(ki.isSafe());
		Assert.assertFalse(ki.wasUnkown());
		Assert.assertTrue(ki.isViolatedCheckUnknown());
		Assert.assertEquals(Set.of("e1", "e2"), names(ki.getPossibleErrorStates()));
	}

	@Test
	public void solverDiesWhileReadingTheMarker() throws AutomataLibraryException {
		mScript.mDie = true;
		final KInduction<Letter, State> ki = twoErrors("(> x 0)", "(< x 0)");
		Assert.assertFalse(ki.isSafe());
		Assert.assertTrue(ki.isViolatedCheckUnknown());
	}

	@Test
	public void solverDiesWithACoverLeft() {
		mFilter.mNoViolation = Set.of("e2");
		mScript.mDie = true;
		Assert.assertThrows(SMTLIBException.class, () -> twoErrors("(> x 0)", "(< x 0)"));
	}

	@Test
	public void timeoutWhileReadingTheMarkerPropagates() throws AutomataLibraryException {
		mScript.mTimeout = KInductionErrorStateTest::isMarker;
		Assert.assertThrows(ToolchainCanceledException.class, () -> twoErrors("(> x 0)", "(< x 0)"));
	}

	// ------------------------------------------------------------------------------------------------------------
	// The queries
	// ------------------------------------------------------------------------------------------------------------

	@Test
	public void oneErrorNeedsNoMarker() throws AutomataLibraryException {
		mScript.mFail = term -> true;
		final KInduction<Letter, State> ki = run(() -> edge("init", "e1", "(> x 0)", 1), "e1");
		Assert.assertEquals("e1", ki.getWaypoints().getErrorState().mName);
		Assert.assertEquals(KInductionWaypoints.Level.TARGET_ONLY, ki.getWaypoints().getLevel());
		Assert.assertTrue(mScript.mAsserted.stream().noneMatch(term -> term.contains(MARKER)));
	}

	@Test
	public void stepCaseIsTheSameWithAndWithoutMarker() throws AutomataLibraryException {
		for (final int k : List.of(1, 2, 3)) {
			final List<String> without = assertedBy(Kind.STEP, k, false);
			final List<String> with = assertedBy(Kind.STEP, k, true);
			Assert.assertFalse(without.isEmpty());
			Assert.assertEquals(without, with);
			// No single step leads from the initial state through the loop head into an error state.
			Assert.assertEquals(k > 1, assertedBy(Kind.BASE, k, true).stream().anyMatch(t -> t.contains(MARKER)));
			Assert.assertTrue(assertedBy(Kind.BASE, k, false).stream().noneMatch(t -> t.contains(MARKER)));
		}
	}

	/** What the solver gets for one query, with everything it was sent before. */
	private List<String> assertedBy(final Kind kind, final int k, final boolean withMarker)
			throws AutomataLibraryException {
		mScript.exit();
		startSolver();
		buildLoop("(= x (- 1))", "(= x (- 5))");
		final NestedWordAutomaton<Letter, State> automaton = automaton("e1", "e2");
		final PcTransitionSystem<CallNode<State>> system =
				KInduction.buildTransitionSystem(mServices, mLogger, mCsToolkit, automaton).system();
		final Object lock = new Object();
		mMgdScript.lock(lock);
		final IndexedConstantVars constants =
				new IndexedConstantVars(mScript, new HashMap<>(), "ki", system.getCounterSort());
		final ErrorMarker<CallNode<State>, State> marker = withMarker ? new ErrorMarker<>(mMgdScript, lock, MARKER,
				system.getCounterSort(), system.getTargetStates(PcTransitionSystem.FINAL), CallNode::getState) : null;
		final KInductionQuery<CallNode<State>> query =
				new KInductionQuery<>(system, mMgdScript, lock, constants, true, "", marker);
		mScript.mAsserted.clear();
		final List<Term> invariants = query.prepare(k, Collections.emptyMap());
		mMgdScript.push(lock, 1);
		query.assertQuery(kind, k, invariants);
		mMgdScript.pop(lock, 1);
		mMgdScript.unlock(lock);
		return List.copyOf(mScript.mAsserted);
	}

	// ------------------------------------------------------------------------------------------------------------
	// Error states that are no violation
	// ------------------------------------------------------------------------------------------------------------

	@Test
	public void violationIsFoundAfterACover() throws AutomataLibraryException {
		mFilter.mNoViolation = Set.of("e2");
		// e2 is reachable one step before e1
		assertViolation(loop("(= x 2)", "(= x 1)"), "e1", KInductionWaypoints.Level.FULL);
		Assert.assertEquals(Set.of("e2"), mFilter.mReached);
	}

	@Test
	public void violationAndCoverAtTheSameK() throws AutomataLibraryException {
		for (final String cover : List.of("e1", "e2")) {
			mScript.exit();
			startSolver();
			mFilter.mNoViolation = Set.of(cover);
			assertViolation(twoErrors("(> x 0)", "(< x 0)"), "e1".equals(cover) ? "e2" : "e1",
					KInductionWaypoints.Level.FULL);
		}
	}

	@Test
	public void proofAfterACover() throws AutomataLibraryException {
		mFilter.mNoViolation = Set.of("e2");
		// The loop sets x to 1, so x = 5 is refuted by the step case with k = 2, and e2 is reachable with k = 2.
		final KInduction<Letter, State> ki = run(() -> {
			assignment("init", "head", "0", 1);
			assignment("head", "head", "1", 2);
			edge("head", "e1", "(= x 5)", 3);
			edge("head", "e2", "(= x 1)", 4);
		}, "e1", "e2");
		Assert.assertTrue(ki.isSafe());
		Assert.assertEquals(Set.of("e2"), mFilter.mReached);
		Assert.assertEquals("the whole system does reach an error state", Optional.empty(),
				ki.computeWitnessInvariants(mServices, SimplificationTechnique.NONE, (state, variable) -> true));
	}

	@Test
	public void onlyACoverIsNoViolation() throws AutomataLibraryException {
		mFilter.mNoViolation = Set.of("e1");
		final KInduction<Letter, State> ki = run(() -> edge("init", "e1", "(> x 0)", 1), "e1");
		Assert.assertTrue(ki.isSafe());
		Assert.assertEquals(Set.of("e1"), mFilter.mReached);
	}

	@Test
	public void unreadableMarkerWithOnlyACoverReachable() throws AutomataLibraryException {
		mFilter.mNoViolation = Set.of("e2");
		mScript.mFail = KInductionErrorStateTest::isMarker;
		final KInduction<Letter, State> ki = twoErrors("(and (> x 0) (< x 0))", "(> x 0)");
		Assert.assertFalse(ki.isSafe());
		Assert.assertTrue(ki.wasUnkown());
		Assert.assertFalse(ki.isViolatedCheckUnknown());
		Assert.assertEquals(Set.of(), mFilter.mReached);
	}

	@Test
	public void unreadableMarkerWithACoverAndTwoViolations() throws AutomataLibraryException {
		mFilter.mNoViolation = Set.of("e2");
		mScript.mFail = KInductionErrorStateTest::isMarker;
		final KInduction<Letter, State> ki = run(() -> {
			edge("init", "e1", "(> x 0)", 1);
			edge("init", "e2", "(< x 0)", 2);
			edge("init", "e3", "(> x 5)", 3);
		}, "e1", "e2", "e3");
		Assert.assertTrue(ki.isViolatedCheckUnknown());
		Assert.assertEquals(Set.of("e1", "e3"), names(ki.getPossibleErrorStates()));
		Assert.assertEquals(Set.of(), mFilter.mReached);
	}

	// ------------------------------------------------------------------------------------------------------------
	// Programs
	// ------------------------------------------------------------------------------------------------------------

	private interface Program {
		KInduction<Letter, State> run() throws AutomataLibraryException;
	}

	private void assertViolationAgain(final Program program, final String errorState)
			throws AutomataLibraryException {
		mScript.exit();
		startSolver();
		Assert.assertEquals(errorState, program.run().getWaypoints().getErrorState().mName);
	}

	private static void assertViolation(final KInduction<Letter, State> ki, final String errorState,
			final KInductionWaypoints.Level level) {
		Assert.assertFalse(ki.isSafe());
		Assert.assertFalse(ki.wasUnkown());
		Assert.assertFalse(ki.isViolatedCheckUnknown());
		Assert.assertEquals(errorState, ki.getWaypoints().getErrorState().mName);
		Assert.assertEquals(level, ki.getWaypoints().getLevel());
		Assert.assertEquals(errorState, ki.getWaypoints().getTargetLetter().mTarget);
	}

	/** Two error states, right after the initial state. */
	private KInduction<Letter, State> twoErrors(final String guard1, final String guard2)
			throws AutomataLibraryException {
		return run(() -> {
			edge("init", "e1", guard1, 1);
			edge("init", "e2", guard2, 2);
		}, "e1", "e2");
	}

	/** x = 0; while (*) x++, with two error states at the loop head. */
	private KInduction<Letter, State> loop(final String guard1, final String guard2)
			throws AutomataLibraryException {
		return run(() -> buildLoop(guard1, guard2), "e1", "e2");
	}

	private void buildLoop(final String guard1, final String guard2) {
		assignment("init", "head", "0", 1);
		assignment("head", "head", "(+ x 1)", 2);
		edge("head", "e1", guard1, 3);
		edge("head", "e2", guard2, 4);
	}

	private KInduction<Letter, State> run(final Runnable program, final String... errorStates)
			throws AutomataLibraryException {
		program.run();
		return new KInduction<>(mServices, mLogger, mCsToolkit, automaton(errorStates), null, IInvariantSupplier.none(),
				false, true, null, BmcSchedule.never(), mFilter);
	}

	private NestedWordAutomaton<Letter, State> automaton(final String... errorStates) {
		mAutomaton = new NestedWordAutomaton<>(new AutomataLibraryServices(mServices),
				new VpAlphabet<>(new LinkedHashSet<>(mLetters)), () -> state("empty stack"));
		mAutomaton.addState(true, false, state("init"));
		if (mLetters.stream().anyMatch(letter -> "head".equals(letter.mTarget))) {
			mAutomaton.addState(false, false, state("head"));
		}
		for (final String errorState : errorStates) {
			mAutomaton.addState(false, true, state(errorState));
		}
		mTransitions.forEach(Runnable::run);
		return mAutomaton;
	}

	private void edge(final String source, final String target, final String guard, final int line) {
		add(source, target, TransFormulaBuilder.constructTransFormulaFromTerm(parse(guard), Set.of(mX), mMgdScript),
				line);
	}

	private void assignment(final String source, final String target, final String value, final int line) {
		add(source, target, TransFormulaBuilder.constructAssignment(List.of(mX), List.of(parse(value)), mSymbolTable,
				mMgdScript), line);
	}

	private void add(final String source, final String target, final UnmodifiableTransFormula formula,
			final int line) {
		final Letter letter = new Letter(formula, target, line);
		mLetters.add(letter);
		mTransitions.add(() -> mAutomaton.addInternalTransition(state(source), letter, state(target)));
	}

	private State state(final String name) {
		return mStates.computeIfAbsent(name, n -> new State(n, mStates.size(), mScript.term("true")));
	}

	private static Set<String> names(final Set<State> states) {
		return states.stream().map(state -> state.mName).collect(Collectors.toSet());
	}

	private Term parse(final String term) {
		return SmtParserUtils.parseWithVariables(term, mServices, mMgdScript, mSymbolTable);
	}

	private static boolean isConstant(final Term term) {
		return term.toString().matches("[\\w|~.#]+");
	}

	private static boolean isMarker(final Term term) {
		return term.toString().equals(MARKER);
	}

	/** K-induction asks a state for its procedure, so it has to have a location. */
	private static final class State extends SPredicate {
		private static final long serialVersionUID = 1L;

		private final String mName;

		private State(final String name, final int serialNumber, final Term formula) {
			super(new IcfgLocation(new StringDebugIdentifier(name), PROCEDURE), serialNumber, formula, Set.of(),
					Set.of(), formula);
			mName = name;
		}
	}

	private static final class Filter implements IErrorStateFilter<State> {
		private Set<String> mNoViolation = Set.of();
		private final Set<String> mReached = new LinkedHashSet<>();

		@Override
		public boolean isViolation(final State state) {
			return !mNoViolation.contains(state.mName);
		}

		@Override
		public void reached(final State state) {
			Assert.assertTrue(state.mName + " reached twice", mReached.add(state.mName));
		}
	}

	private static final class Letter extends BasePayloadContainer implements IInternalAction {
		private static final long serialVersionUID = 1L;

		private final transient UnmodifiableTransFormula mFormula;
		private final String mTarget;
		private final int mLine;

		private Letter(final UnmodifiableTransFormula formula, final String target, final int line) {
			mFormula = formula;
			mTarget = target;
			mLine = line;
			new DefaultLocation("test.c", line, line, 1, 1).annotate(this);
		}

		@Override
		public String getPrecedingProcedure() {
			return PROCEDURE;
		}

		@Override
		public String getSucceedingProcedure() {
			return PROCEDURE;
		}

		@Override
		public UnmodifiableTransFormula getTransformula() {
			return mFormula;
		}

		/** Not the identity, so that the automaton has the same order of its letters in every run. */
		@Override
		public int hashCode() {
			return mLine;
		}

		@Override
		public boolean equals(final Object other) {
			return this == other;
		}
	}

	/** A solver that cannot give the values of some terms, and that records what is asserted. */
	private static final class UnreadableValuesScript extends WrapperScript {
		private Predicate<Term> mFail = term -> false;
		private Predicate<Term> mQuantifier = term -> false;
		private Predicate<Term> mTimeout = term -> false;
		private boolean mDie;
		private final List<String> mAsserted = new ArrayList<>();

		private UnreadableValuesScript(final Script script) {
			super(script);
		}

		@Override
		public LBool assertTerm(final Term term) {
			mAsserted.add(term.toStringDirect());
			return super.assertTerm(term);
		}

		@Override
		public Map<Term, Term> getValue(final Term[] terms) {
			if (mDie) {
				super.exit();
			}
			final Map<Term, Term> result = new HashMap<>(super.getValue(terms));
			for (final Term term : terms) {
				if (mTimeout.test(term)) {
					throw new ToolchainCanceledException(KInductionErrorStateTest.class, "reading a value");
				}
				if (mFail.test(term)) {
					throw new SMTLIBException("Unexpected Exception while parsing", new IllegalStateException(
							"cannot parse the value of " + term));
				}
				if (mQuantifier.test(term)) {
					final TermVariable i = variable("i", SmtSortUtils.getIntSort(this));
					result.replaceAll((key, value) -> quantifier(Script.FORALL, new TermVariable[] { i },
							term("=", i, numeral("0"))));
				}
			}
			return result;
		}
	}
}
