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
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import org.junit.After;
import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryException;
import de.uni_freiburg.informatik.ultimate.automata.AutomataLibraryServices;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.NestedWordAutomaton;
import de.uni_freiburg.informatik.ultimate.automata.nestedword.VpAlphabet;
import de.uni_freiburg.informatik.ultimate.core.lib.models.BasePayloadContainer;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.DefaultLocation;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger.LogLevel;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.CallNode;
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
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormulaUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramNonOldVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramVarUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.SmtParserUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.SPredicate;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.scripttransfer.HistoryRecordingScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PureSubstitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.test.mocks.UltimateMocks;
import de.uni_freiburg.informatik.ultimate.util.datastructures.SerialProvider;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * Tests what {@link ArrayElementCandidates} proposes for small loops. Candidates are compared up to equivalence, since
 * their form depends on how the steps are composed.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public class ArrayElementCandidatesTest {

	private static final String PROCEDURE = "proc";

	private IUltimateServiceProvider mServices;
	private ILogger mLogger;
	private Script mScript;
	private ManagedScript mMgdScript;
	private CfgSmtToolkit mCsToolkit;
	private DefaultIcfgSymbolTable mSymbolTable;
	private final Map<String, IProgramNonOldVar> mVars = new LinkedHashMap<>();
	private final List<Letter> mLetters = new ArrayList<>();
	private final Map<String, State> mStates = new LinkedHashMap<>();

	@Before
	public void setUp() {
		mServices = UltimateMocks.createUltimateServiceProviderMock(LogLevel.WARN);
		mLogger = mServices.getLoggingService().getLogger(ArrayElementCandidatesTest.class);
		mScript = new HistoryRecordingScript(UltimateMocks.createZ3Script(LogLevel.WARN));
		mMgdScript = new ManagedScript(mServices, mScript);
		mScript.setLogic(Logics.ALL);
		mSymbolTable = new DefaultIcfgSymbolTable();
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		final Sort array = SmtSortUtils.getArraySort(mScript, intSort, intSort);
		final HashRelation<String, IProgramNonOldVar> modifiable = new HashRelation<>();
		final Map<String, Sort> sorts = new LinkedHashMap<>();
		for (final String name : List.of("h", "i", "k", "n", "v", "w")) {
			sorts.put(name, intSort);
		}
		for (final String name : List.of("a", "b", "c")) {
			sorts.put(name, array);
		}
		sorts.put("m", SmtSortUtils.getArraySort(mScript, intSort, array));
		sorts.forEach((name, sort) -> {
			final IProgramNonOldVar pv = ProgramVarUtils.constructGlobalProgramVarPair(name, sort, mMgdScript, null);
			mSymbolTable.add(pv);
			modifiable.addPair(PROCEDURE, pv);
			mVars.put(name, pv);
		});
		mCsToolkit = new CfgSmtToolkit(new ModifiableGlobalsTable(modifiable), mMgdScript, mSymbolTable,
				Set.of(PROCEDURE), Collections.emptyMap(), Collections.emptyMap(),
				new IcfgEdgeFactory(new SerialProvider()),
				new ConcurrencyInformation(Collections.emptyMap(), Collections.emptyMap(), Collections.emptySet()),
				new SmtFunctionsAndAxioms(mMgdScript));
	}

	@After
	public void tearDown() {
		mScript.exit();
	}

	@Test
	public void constantUpwards() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "inc", "a", "(store a k 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a i) 7)))");
		final Set<Term> candidates = candidatesAtHead();
		assertProposed(candidates, "(or (<= k i) (= (select a i) 7))", "(or (>= k i) (= (select a i) 7))", "(< i n)");
		assertNotProposed(candidates, "(= (select a i) 7)", "(< k n)");
	}

	@Test
	public void constantDownwards() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "(- n 1)");
		assume("head", "body", "(>= k 0)");
		assign("body", "inc", "a", "(store a k 7)");
		assign("inc", "head", "k", "(- k 1)");
		assume("head", "error", "(and (< k 0) (not (= (select a i) 7)))");
		assertProposed(candidatesAtHead(), "(or (>= k i) (= (select a i) 7))", "(>= i 0)");
	}

	@Test
	public void copyWithTemporaryVariable() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n) (= b c))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "write", "v", "(select b k)");
		assign("write", "inc", "a", "(store a k v)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a i) (select c i))))");
		assertProposed(candidatesAtHead(), "(or (<= k i) (= (select a i) (select c i)))",
				"(= (select b i) (select c i))", "(< i n)");
	}

	@Test
	public void stepOfTwo() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "inc", "a", "(store (store a k 7) (+ k 1) 7)");
		assign("inc", "head", "k", "(+ k 2)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a i) 7)))");
		assertProposed(candidatesAtHead(), "(or (<= k i) (= (select a i) 7))", "(or (<= (+ k 1) i) (= (select a i) 7))",
				"(= (mod (- i k) 2) 0)");
	}

	/** The index of the write is only known through two variables. */
	@Test
	public void indexInTemporaryVariables() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "index", "v", "(+ k 5)");
		assign("index", "write", "w", "v");
		assign("write", "inc", "a", "(store a w 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a (+ i 5)) 7)))");
		assertProposed(candidatesAtHead(), "(or (<= k i) (= (select a (+ i 5)) 7))", "(< i n)");
	}

	/** {@code for (k = n; k > 0; k--) a[k - 1] = 7}, where the index is only known as {@code k = v + 1}. */
	@Test
	public void indexToBeSolvedFor() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "n");
		assume("head", "body", "(> k 0)");
		assume("body", "havoced", "true");
		havoc("havoced", "index", "v");
		assume("index", "write", "(= k (+ v 1))");
		assign("write", "inc", "a", "(store a v 7)");
		assign("inc", "head", "k", "v");
		assume("head", "error", "(and (not (> k 0)) (not (= (select a i) 7)))");
		assertProposed(candidatesAtHead(), "(or (>= (- k 1) i) (= (select a i) 7))", "(>= i 0)");
	}

	/**
	 * An array at a place in storage, as in Solidity: the sum of place and index may wrap around. The error has
	 * one property for each of the two cases.
	 */
	@Test
	public void indexThatMayWrapAround() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n) (<= 0 h) (< h 1000) (< (+ h n) 1001))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "write", "v", "(ite (< (+ h k) 1000) (+ h k) (- (+ h k) 1000))");
		assign("write", "inc", "a", "(store a v 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) "
				+ "(not (= (select a (ite (< (+ h i) 1000) (+ h i) (- (+ h i) 1000))) 7)))");
		assertProposed(candidatesAtHead(),
				"(or (<= k i) (= (select a (+ h i)) 7))", "(or (<= k i) (= (select a (- (+ h i) 1000)) 7))", "(< i n)");
	}

	/** Memory of Solidity: each element has 32 bytes. */
	@Test
	public void indexWithAFactor() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "write", "v", "(+ h (* 32 k))");
		assign("write", "inc", "a", "(store a v 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a (+ h (* 32 i))) 7)))");
		assertProposed(candidatesAtHead(), "(or (<= k i) (= (select a (+ h (* 32 i))) 7))", "(< i n)");
	}

	@Test
	public void definedFunctions() throws AutomataLibraryException {
		final Sort intSort = SmtSortUtils.getIntSort(mScript);
		final TermVariable x = mScript.variable("x", intSort);
		final TermVariable y = mScript.variable("y", intSort);
		mScript.defineFun("less", new TermVariable[] { x, y }, SmtSortUtils.getBoolSort(mScript),
				mScript.term("<", x, y));
		assume("init", "pre", "(and (<= 0 i) (less i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(less k n)");
		assign("body", "inc", "a", "(store a k 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (less k n)) (not (= (select a i) 7)))");
		assertProposed(candidatesAtHead(), "(or (<= k i) (= (select a i) 7))", "(< i n)");
	}

	@Test
	public void secondLoopKeepsWhatTheFirstWrote() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "inc", "a", "(store a k 7)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "between", "(not (< k n))");
		assign("between", "head2", "k", "0");
		assume("head2", "body2", "(< k n)");
		assign("body2", "inc2", "b", "(store b k (select a k))");
		assign("inc2", "head2", "k", "(+ k 1)");
		assume("head2", "error", "(and (not (< k n)) (not (= (select b i) 7)))");
		assertProposed(candidatesAt("head2"), "(or (<= k i) (= (select b i) 7))", "(= (select a i) 7)", "(< i n)");
		assertProposed(candidatesAt("head"), "(or (<= k i) (= (select a i) 7))", "(< i n)");
	}

	@Test
	public void nothingWithoutAWrite() throws AutomataLibraryException {
		assume("init", "pre", "(and (<= 0 i) (< i n))");
		assign("pre", "head", "k", "0");
		assume("head", "inc", "(< k n)");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a i) 7)))");
		Assert.assertEquals(Map.of(), candidates());
	}

	@Test
	public void nothingIfTheIndexChanges() throws AutomataLibraryException {
		assign("init", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "index", "a", "(store a k 7)");
		assign("index", "inc", "i", "k");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select a i) 7)))");
		Assert.assertEquals(Map.of(), candidates());
	}

	@Test
	public void nothingForTwoDimensions() throws AutomataLibraryException {
		assign("init", "head", "k", "0");
		assume("head", "body", "(< k n)");
		assign("body", "inc", "m", "(store m k (store (select m k) k 7))");
		assign("inc", "head", "k", "(+ k 1)");
		assume("head", "error", "(and (not (< k n)) (not (= (select (select m i) i) 7)))");
		Assert.assertEquals(Map.of(), candidates());
	}

	// ------------------------------------------------------------------------------------------------------------

	private void assertProposed(final Set<Term> candidates, final String... expected) {
		for (final String term : expected) {
			Assert.assertTrue(term + " is not in " + candidates, isProposed(candidates, term));
		}
	}

	private void assertNotProposed(final Set<Term> candidates, final String... terms) {
		for (final String term : terms) {
			Assert.assertFalse(term + " is in " + candidates, isProposed(candidates, term));
		}
	}

	private boolean isProposed(final Set<Term> candidates, final String expected) {
		final Term term = parse(expected);
		return candidates.stream().anyMatch(candidate -> SmtUtils.checkSatTerm(mScript,
				mScript.term("distinct", closed(candidate), closed(term))) == LBool.UNSAT);
	}

	private Term closed(final Term term) {
		final Map<Term, Term> constants = new HashMap<>();
		mVars.values().forEach(pv -> constants.put(pv.getTermVariable(), pv.getDefaultConstant()));
		return PureSubstitution.apply(mMgdScript, constants, term);
	}

	private Set<Term> candidatesAtHead() throws AutomataLibraryException {
		return candidatesAt("head");
	}

	private Set<Term> candidatesAt(final String head) throws AutomataLibraryException {
		return candidates().getOrDefault(head, Set.of());
	}

	/** The candidates per state. */
	private Map<String, Set<Term>> candidates() throws AutomataLibraryException {
		final PcTransitionSystem<CallNode<State>> system =
				KInduction.buildTransitionSystem(mServices, mLogger, mCsToolkit, automaton()).system();
		final Map<Integer, Set<Term>> perPc = ArrayElementCandidates.compute(mServices, mLogger, mMgdScript,
				system.getVars(), system.stepComposer(mServices, mLogger, mMgdScript));
		final Set<TermVariable> stateVars = new LinkedHashSet<>();
		for (final IProgramVar pv : system.getVars()) {
			stateVars.add(pv.getTermVariable());
		}
		perPc.values().forEach(terms -> terms.forEach(term -> Assert.assertTrue(term + " is not over the state",
				stateVars.containsAll(Arrays.asList(term.getFreeVars())))));
		final Map<String, Set<Term>> result = new LinkedHashMap<>();
		system.getHeadNodes().forEach((node, pc) -> {
			if (perPc.containsKey(pc)) {
				result.put(node.getState().mName, perPc.get(pc));
			}
		});
		Assert.assertEquals("candidates only at loop heads", perPc.size(), result.size());
		return result;
	}

	private NestedWordAutomaton<Letter, State> automaton() {
		final NestedWordAutomaton<Letter, State> automaton =
				new NestedWordAutomaton<>(new AutomataLibraryServices(mServices),
						new VpAlphabet<>(new LinkedHashSet<>(mLetters)), () -> new State("empty stack", -1, mScript));
		mStates.forEach((name, state) -> automaton.addState("init".equals(name), "error".equals(name), state));
		mLetters.forEach(letter -> automaton.addInternalTransition(state(letter.mSource), letter, state(letter.mTarget)));
		return automaton;
	}

	private void assume(final String source, final String target, final String guard) {
		add(source, target, TransFormulaBuilder.constructTransFormulaFromTerm(parse(guard),
				Set.copyOf(mVars.values()), mMgdScript));
	}

	private void assign(final String source, final String target, final String variable, final String value) {
		add(source, target, TransFormulaBuilder.constructAssignment(List.of(mVars.get(variable)),
				List.of(parse(value)), mSymbolTable, mMgdScript));
	}

	private void havoc(final String source, final String target, final String variable) {
		add(source, target, TransFormulaUtils.constructHavoc(Set.of(mVars.get(variable)), mMgdScript));
	}

	private void add(final String source, final String target, final UnmodifiableTransFormula formula) {
		state(source);
		state(target);
		mLetters.add(new Letter(formula, source, target, mLetters.size() + 1));
	}

	private State state(final String name) {
		return mStates.computeIfAbsent(name, n -> new State(n, mStates.size(), mScript));
	}

	private Term parse(final String term) {
		return SmtParserUtils.parseWithVariables(term, mServices, mMgdScript, mSymbolTable);
	}

	private static final class State extends SPredicate {
		private static final long serialVersionUID = 1L;

		private final String mName;

		private State(final String name, final int serialNumber, final Script script) {
			super(new IcfgLocation(new StringDebugIdentifier(name), PROCEDURE), serialNumber, script.term("true"),
					Set.of(), Set.of(), script.term("true"));
			mName = name;
		}
	}

	private static final class Letter extends BasePayloadContainer implements IInternalAction {
		private static final long serialVersionUID = 1L;

		private final transient UnmodifiableTransFormula mFormula;
		private final String mSource;
		private final String mTarget;
		private final int mLine;

		private Letter(final UnmodifiableTransFormula formula, final String source, final String target,
				final int line) {
			mFormula = formula;
			mSource = source;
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
}
