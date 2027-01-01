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
package de.uni_freiburg.informatik.ultimate.lib.kinduction;

import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;

import de.uni_freiburg.informatik.ultimate.core.lib.exceptions.ToolchainCanceledException;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcStepComposer;
import de.uni_freiburg.informatik.ultimate.lib.kinduction.encoding.PcTransitionSystem;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.PureSubstitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtSortUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils.SimplificationTechnique;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.NnfTransformer.QuantifierHandling;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.AffineTerm;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.polynomials.PolynomialTermTransformer;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier.PartialQuantifierElimination;
import de.uni_freiburg.informatik.ultimate.logic.AnnotatedTerm;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.FormulaUnLet;
import de.uni_freiburg.informatik.ultimate.logic.FormulaUnLet.UnletType;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;

/**
 * Proposes loop invariants for loops that write an array element by element: "the loop has not reached the element yet,
 * or the element already has its new value". For the loop
 *
 * <pre>
 *   while (k &lt; n) { a[k] := b[k]; k := k + 1; }   assert a[i] == b[i];
 * </pre>
 *
 * this is {@code k <= i || a[i] == b[i]}, with which the assertion is 1-inductive. Interpolation only finds it once a
 * trace writes elements before and after {@code i}, if at all.
 * <p>
 * The parts are read off the {@link PcTransitionSystem}:
 * <ul>
 * <li>the <b>property</b> {@code P}: the negation of a literal of a step into an error that reads an element
 * {@code a[t]} of an array;
 * <li>the <b>index</b> {@code e} of every write {@code store(a, e, v)} in a loop that does not change {@code t};
 * <li>the <b>guarded properties</b> {@code e <= t || P} and {@code e >= t || P}, for loops that count upwards and
 * downwards. If the counter {@code e} is changed by a constant {@code d}, also that {@code t - e} is divisible by it.
 * <li>the <b>side facts</b> their proof may need: {@code P} where a loop does not write {@code a}, {@code P} for an
 * array {@code c} the loop copies from ({@code c[t]} instead of {@code a[t]}), and the guards of the error and of the
 * loop's exits, as they are or for the element in question ({@code k < n} becomes {@code t < n}).
 * </ul>
 * The index of a write may be a temporary variable, which is replaced by what the step assigns to it. If the index has
 * cases, as an addition that may wrap around ({@code ite(h + k < m, h + k, h + k - m)}), each case is compared with the
 * same case of the index in the property. So the guard is about the counter, {@code k <= i}, and not about the place
 * {@code h + k}, which may wrap around at the end of the loop.
 * <p>
 * Nothing here says that a candidate is an invariant. Who uses them must check that they are inductive.
 * <p>
 * Only for arrays with one integer index. A program without a loop that writes an array of the property costs no solver
 * query.
 *
 * @author Max Barth (max.barth@lmu.de)
 */
public final class ArrayElementCandidates {

	/** How many properties are looked at; copies of copies add new ones. */
	private static final int MAX_PROPERTIES = 40;
	/** How many candidates are proposed at most, over all pc values. */
	private static final int MAX_CANDIDATES = 400;
	/** How many terms an index may stand for, after its temporary variables are replaced and its cases are separated. */
	private static final int MAX_FORMS = 8;
	/** The largest step of a counter for which divisibility is proposed. */
	private static final BigInteger MAX_STEP = BigInteger.valueOf(64);

	/** {@code formula} reads the element {@code array[index]}. */
	private record Property(Term formula, TermVariable array, Term index) {
	}

	/** {@code array[index]} */
	private record Access(TermVariable array, Term index) {
	}

	/**
	 * A loop: everything about the steps between pc values that are on a common cycle.
	 *
	 * @param pcs
	 *            the pc values
	 * @param assigned
	 *            the variables some step assigns
	 * @param writes
	 *            the indices of the writes, per sort of the array
	 * @param reads
	 *            the reads
	 * @param steps
	 *            the constants that are added to a variable, per variable
	 */
	private record Loop(Set<Integer> pcs, Set<TermVariable> assigned, Map<Sort, Set<Term>> writes, Set<Access> reads,
			Map<TermVariable, Set<BigInteger>> steps) {

		boolean changes(final Term term, final TermVariable except) {
			return Arrays.stream(term.getFreeVars()).anyMatch(tv -> tv != except && assigned.contains(tv));
		}
	}

	private final IUltimateServiceProvider mServices;
	private final ILogger mLogger;
	private final ManagedScript mMgdScript;
	private final Script mScript;
	private final PcStepComposer<?> mComposer;
	private final Set<TermVariable> mStateVars = new HashSet<>();
	private final Map<Integer, Set<Term>> mResult = new LinkedHashMap<>();
	private int mSize;

	private ArrayElementCandidates(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript mgdScript, final Set<IProgramVar> vars, final PcStepComposer<?> composer) {
		mServices = services;
		mLogger = logger;
		mMgdScript = mgdScript;
		mScript = mgdScript.getScript();
		mComposer = composer;
		vars.forEach(pv -> mStateVars.add(pv.getTermVariable()));
	}

	/**
	 * @param services
	 *            their timer limits how long this may take; a {@link ToolchainCanceledException} says that it is over
	 * @param vars
	 *            the variables of the system
	 * @param composer
	 *            the steps of the system, over the script {@code mgdScript}, which must not be locked
	 * @return candidates over the term variables of the program variables, per pc value; never for
	 *         {@link PcTransitionSystem#INIT} and {@link PcTransitionSystem#FINAL}
	 */
	public static Map<Integer, Set<Term>> compute(final IUltimateServiceProvider services, final ILogger logger,
			final ManagedScript mgdScript, final Set<IProgramVar> vars, final PcStepComposer<?> composer) {
		final ArrayElementCandidates candidates =
				new ArrayElementCandidates(services, logger, mgdScript, vars, composer);
		candidates.compute();
		return candidates.mResult;
	}

	/** @return true if {@code term} writes an array, so that {@link #compute} may have something to propose */
	public static boolean writesArray(final Term term) {
		final boolean[] found = new boolean[1];
		forEachSubterm(expand(term), subterm -> found[0] |= isWrite(subterm));
		return found[0];
	}

	private void compute() {
		final Set<Term> facts = new LinkedHashSet<>();
		final Deque<Property> open = new ArrayDeque<>();
		final Set<Property> properties = new LinkedHashSet<>();
		for (final int source : mComposer.predecessors(PcTransitionSystem.FINAL)) {
			for (final Term formula : avoided(source, PcTransitionSystem.FINAL)) {
				addProperty(formula, facts, properties, open);
			}
		}
		if (properties.isEmpty()) {
			return;
		}
		final List<Loop> loops = new ArrayList<>();
		for (final Set<Integer> pcs : cycles()) {
			final Loop loop = loop(pcs);
			loops.add(loop);
			if (properties.stream().anyMatch(p -> loop.writes().containsKey(p.array().getSort()))) {
				// What keeps the loop from being left, e.g. its condition.
				for (final int pc : pcs) {
					successors(pc).stream().filter(to -> !pcs.contains(to) && to != PcTransitionSystem.FINAL)
							.forEach(to -> avoided(pc, to).stream().filter(term -> accesses(term).isEmpty())
									.forEach(facts::add));
				}
			}
		}
		while (!open.isEmpty()) {
			final Property property = open.poll();
			for (final Loop loop : loops) {
				for (final Term copied : propose(property, loop, facts)) {
					addProperty(copied, facts, properties, open);
				}
			}
		}
		// Without a guarded property the rest is of no use.
		if (loops.stream().noneMatch(loop -> properties.stream().anyMatch(p -> isWritten(p, loop)))) {
			mResult.clear();
			mSize = 0;
		}
		mLogger.info("ArrayElementCandidates: %d candidate(s) at %d pc value(s) from %d propert(ies)", mSize,
				mResult.size(), properties.size());
	}

	private static boolean isWritten(final Property property, final Loop loop) {
		return loop.assigned().contains(property.array()) && !loop.changes(property.formula(), property.array())
				&& loop.writes().containsKey(property.array().getSort());
	}

	/**
	 * Proposes candidates for {@code property} in {@code loop}.
	 *
	 * @return the property for every array the loop may copy from
	 */
	private Set<Term> propose(final Property property, final Loop loop, final Set<Term> facts) {
		final Term index = property.index();
		if (!loop.assigned().contains(property.array())) {
			if (!loop.changes(property.formula(), null)) {
				add(loop, property.formula());
			}
			return Set.of();
		}
		if (!isWritten(property, loop)) {
			return Set.of();
		}
		final Set<Term> copied = new LinkedHashSet<>();
		facts.stream().filter(fact -> !loop.changes(fact, null)).forEach(fact -> add(loop, fact));
		for (final Term written : loop.writes().get(property.array().getSort())) {
			proposeGuarded(property, loop, written, facts);
			for (final Access read : loop.reads()) {
				if (read.index() == written && read.array() != property.array()
						&& read.array().getSort() == property.array().getSort()) {
					copied.add(PureSubstitution.apply(mMgdScript,
							Map.of(select(property.array(), index), select(read.array(), index)), property.formula()));
				}
			}
		}
		return copied;
	}

	/** Proposes that the loop, which writes at {@code written}, has not reached the element or {@code property} holds. */
	private void proposeGuarded(final Property property, final Loop loop, final Term written, final Set<Term> facts) {
		final List<Term> places = cases(written);
		final List<Term> elements = cases(property.index());
		for (int i = 0; i < places.size(); i++) {
			for (int j = 0; j < elements.size(); j++) {
				// The same cases belong together, e.g. both without a wrap-around.
				if (i == j || places.size() != elements.size()) {
					proposeGuarded(property, loop, places.get(i), elements.get(j), facts);
				}
			}
		}
	}

	private void proposeGuarded(final Property property, final Loop loop, final Term place, final Term element,
			final Set<Term> facts) {
		add(loop, SmtUtils.or(mScript, SmtUtils.leq(mScript, place, element), property.formula()));
		add(loop, SmtUtils.or(mScript, SmtUtils.geq(mScript, place, element), property.formula()));
		for (final TermVariable counter : place.getFreeVars()) {
			for (final BigInteger step : loop.steps().getOrDefault(counter, Set.of())) {
				add(loop, SmtUtils.binaryEquality(mScript,
						SmtUtils.mod(mScript, SmtUtils.minus(mScript, element, place),
								SmtUtils.constructIntValue(mScript, step)),
						SmtUtils.constructIntValue(mScript, BigInteger.ZERO)));
			}
			final Term reached = loop.assigned().contains(counter) ? valueAt(counter, place, element) : null;
			if (reached == null) {
				continue;
			}
			for (final Term fact : facts) {
				final Term forElement = PureSubstitution.apply(mMgdScript, Map.of(counter, reached), fact);
				if (forElement != fact && !loop.changes(forElement, null)) {
					add(loop, forElement);
				}
			}
		}
	}

	/** @return the value of {@code counter} with which {@code place} is {@code element}, or null if none is found */
	private Term valueAt(final TermVariable counter, final Term place, final Term element) {
		if (place == counter) {
			return element;
		}
		if (!(PolynomialTermTransformer.convert(mScript, place) instanceof final AffineTerm affine)) {
			return null;
		}
		final Rational factor = affine.getVariable2Coefficient().get(counter);
		if (factor == null || affine.getVariable2Coefficient().keySet().stream()
				.anyMatch(t -> t != counter && Arrays.asList(t.getFreeVars()).contains(counter))) {
			return null;
		}
		if (!(PolynomialTermTransformer.convert(mScript,
				SmtUtils.minus(mScript, element, place)) instanceof final AffineTerm distance)) {
			return null;
		}
		// counter + (element - place) / factor
		final Map<Term, Rational> value = new HashMap<>(Map.of(counter, Rational.ONE));
		distance.getVariable2Coefficient()
				.forEach((term, coefficient) -> value.merge(term, coefficient.div(factor), Rational::add));
		value.values().removeIf(Rational.ZERO::equals);
		final Rational constant = distance.getConstant().div(factor);
		if (!constant.isIntegral() || !value.values().stream().allMatch(Rational::isIntegral)) {
			return null;
		}
		return new AffineTerm(counter.getSort(), constant, value).toTerm(mScript);
	}

	/** @return {@code term} without its first {@code ite}s, one term for each choice of their branches, in a fixed order */
	private List<Term> cases(final Term term) {
		List<Term> result = List.of(term);
		while (result.size() < MAX_FORMS) {
			final List<Term> next = new ArrayList<>();
			for (final Term form : result) {
				final ApplicationTerm ite = firstIte(form);
				if (ite == null) {
					next.add(form);
				} else {
					next.add(PureSubstitution.apply(mMgdScript, Map.of(ite, ite.getParameters()[1]), form));
					next.add(PureSubstitution.apply(mMgdScript, Map.of(ite, ite.getParameters()[2]), form));
				}
			}
			if (next.equals(result)) {
				break;
			}
			result = next;
		}
		return result;
	}

	private static ApplicationTerm firstIte(final Term term) {
		final ApplicationTerm[] found = new ApplicationTerm[1];
		forEachSubterm(term, subterm -> {
			if (found[0] == null && subterm instanceof final ApplicationTerm application
					&& "ite".equals(application.getFunction().getName())) {
				found[0] = application;
			}
		});
		return found[0];
	}

	private Term select(final TermVariable array, final Term index) {
		return mScript.term("select", array, index);
	}

	private void add(final Loop loop, final Term candidate) {
		if (SmtUtils.isTrueLiteral(candidate) || SmtUtils.isFalseLiteral(candidate)) {
			return;
		}
		for (final int pc : loop.pcs()) {
			if (mSize < MAX_CANDIDATES && mResult.computeIfAbsent(pc, x -> new LinkedHashSet<>()).add(candidate)) {
				mSize++;
			}
		}
	}

	private void addProperty(final Term formula, final Set<Term> facts, final Set<Property> properties,
			final Deque<Property> open) {
		final Set<Access> accesses = accesses(formula);
		if (accesses.isEmpty()) {
			facts.add(formula);
			return;
		}
		for (final Access access : accesses) {
			final Property property = new Property(formula, access.array(), access.index());
			if (properties.size() < MAX_PROPERTIES && properties.add(property)) {
				open.add(property);
			}
		}
	}

	// ------------------------------------------------------------------------------------------------------------
	// Reading the steps
	// ------------------------------------------------------------------------------------------------------------

	/**
	 * @return formulas over the variables before the step, each of which keeps some of the paths from {@code from} to
	 *         {@code to} from being taken: the negated literals of the step
	 */
	private Set<Term> avoided(final int from, final int to) {
		final Step step = step(from, to);
		if (step == null) {
			return Set.of();
		}
		final List<TermVariable> others =
				Arrays.stream(step.formula().getFreeVars()).filter(tv -> !mStateVars.contains(tv)).toList();
		final Term quantified =
				SmtUtils.quantifier(mScript, QuantifiedFormula.EXISTS, others, step.formula());
		final Term eliminated = PartialQuantifierElimination.eliminate(mServices, mMgdScript, quantified,
				SimplificationTechnique.NONE);
		final Set<Term> result = new LinkedHashSet<>();
		forEachLiteral(NnfTransformer.apply(mServices, mMgdScript, QuantifierHandling.KEEP, eliminated), literal -> {
			if (isOverState(literal)) {
				result.add(SmtUtils.not(mScript, literal));
			}
		});
		return result;
	}

	/** Only literals: a disjunction or conjunction is taken apart, also one below a quantifier that is left. */
	private static void forEachLiteral(final Term term, final Consumer<Term> consumer) {
		if (term instanceof final QuantifiedFormula quantified) {
			forEachLiteral(quantified.getSubformula(), consumer);
		} else if (term instanceof final ApplicationTerm application && ("and".equals(application.getFunction().getName())
				|| "or".equals(application.getFunction().getName()))) {
			for (final Term parameter : application.getParameters()) {
				forEachLiteral(parameter, consumer);
			}
		} else if (!SmtUtils.isTrueLiteral(term) && !SmtUtils.isFalseLiteral(term)) {
			consumer.accept(term);
		}
	}

	private Loop loop(final Set<Integer> pcs) {
		final Loop loop = new Loop(pcs, new LinkedHashSet<>(), new LinkedHashMap<>(), new LinkedHashSet<>(),
				new HashMap<>());
		for (final int to : pcs) {
			for (final int from : mComposer.predecessors(to)) {
				if (!pcs.contains(from)) {
					continue;
				}
				final Step step = step(from, to);
				if (step == null) {
					continue;
				}
				loop.assigned().addAll(step.assigned());
				final Map<TermVariable, Set<Term>> definitions = definitions(step.formula());
				forEachSubterm(step.formula(), subterm -> {
					if (isWrite(subterm)) {
						for (final Term index : overState(((ApplicationTerm) subterm).getParameters()[1], definitions)) {
							loop.writes().computeIfAbsent(subterm.getSort(), x -> new LinkedHashSet<>()).add(index);
						}
					}
					addSteps(subterm, loop.steps());
				});
				forEachSubterm(step.formula(), subterm -> {
					if (isRead(subterm)
							&& ((ApplicationTerm) subterm).getParameters()[0] instanceof final TermVariable array
							&& mStateVars.contains(array)) {
						for (final Term index : overState(((ApplicationTerm) subterm).getParameters()[1], definitions)) {
							loop.reads().add(new Access(array, index));
						}
					}
				});
			}
		}
		return loop;
	}

	/**
	 * @return what a step assigns to variables that are not in the state before it: the other sides of their equalities.
	 *         The step may have several paths, so there may be several, and none of them has to hold on all paths.
	 */
	private Map<TermVariable, Set<Term>> definitions(final Term formula) {
		final Map<TermVariable, Set<Term>> result = new HashMap<>();
		forEachSubterm(formula, subterm -> {
			if (subterm instanceof final ApplicationTerm equality && "=".equals(equality.getFunction().getName())
					&& equality.getParameters().length == 2
					&& SmtSortUtils.isIntSort(equality.getParameters()[0].getSort())
					&& Arrays.stream(equality.getFreeVars()).anyMatch(tv -> !mStateVars.contains(tv))) {
				addDefinitions(equality, result);
			}
		});
		return result;
	}

	/** Solves {@code equality} for each variable that is not in the state, e.g. {@code k = t + 1} for {@code t}. */
	private void addDefinitions(final ApplicationTerm equality, final Map<TermVariable, Set<Term>> definitions) {
		final Term difference =
				SmtUtils.minus(mScript, equality.getParameters()[0], equality.getParameters()[1]);
		if (!(PolynomialTermTransformer.convert(mScript, difference) instanceof final AffineTerm affine)) {
			return;
		}
		for (final Map.Entry<Term, Rational> summand : affine.getVariable2Coefficient().entrySet()) {
			if (!(summand.getKey() instanceof final TermVariable tv) || mStateVars.contains(tv)
					|| !summand.getValue().abs().equals(Rational.ONE)) {
				continue;
			}
			final Map<Term, Rational> others = new HashMap<>(affine.getVariable2Coefficient());
			others.remove(tv);
			if (others.keySet().stream().anyMatch(term -> Arrays.asList(term.getFreeVars()).contains(tv))) {
				continue;
			}
			final Rational sign = summand.getValue().negate();
			others.replaceAll((term, coefficient) -> coefficient.mul(sign));
			definitions.computeIfAbsent(tv, x -> new LinkedHashSet<>())
					.add(new AffineTerm(tv.getSort(), affine.getConstant().mul(sign), others).toTerm(mScript));
		}
	}

	/** @return {@code term} over the variables before the step, with the variables in between replaced by their values */
	private Set<Term> overState(final Term term, final Map<TermVariable, Set<Term>> definitions) {
		final Set<Term> result = new LinkedHashSet<>();
		final Set<Term> seen = new HashSet<>();
		final Deque<Term> open = new ArrayDeque<>();
		open.add(term);
		while (!open.isEmpty() && result.size() < MAX_FORMS && seen.size() < MAX_CANDIDATES) {
			final Term next = open.poll();
			if (!seen.add(next)) {
				continue;
			}
			final TermVariable temporary =
					Arrays.stream(next.getFreeVars()).filter(tv -> !mStateVars.contains(tv)).findFirst().orElse(null);
			if (temporary == null) {
				result.add(next);
				continue;
			}
			for (final Term value : definitions.getOrDefault(temporary, Set.of())) {
				open.add(PureSubstitution.apply(mMgdScript, Map.of(temporary, value), next));
			}
		}
		return result;
	}

	/** Notes every constant greater than 1 in a sum with a variable of the state. */
	private void addSteps(final Term term, final Map<TermVariable, Set<BigInteger>> steps) {
		if (!(term instanceof final ApplicationTerm sum) || !"+".equals(sum.getFunction().getName())
				|| !SmtSortUtils.isIntSort(sum.getSort())) {
			return;
		}
		for (final Term summand : sum.getParameters()) {
			final BigInteger constant = constantOf(summand);
			if (constant == null || constant.compareTo(BigInteger.ONE) <= 0 || constant.compareTo(MAX_STEP) > 0) {
				continue;
			}
			for (final TermVariable tv : sum.getFreeVars()) {
				if (mStateVars.contains(tv)) {
					steps.computeIfAbsent(tv, x -> new LinkedHashSet<>()).add(constant);
				}
			}
		}
	}

	/** @return the absolute value of an integer constant, or null */
	private static BigInteger constantOf(final Term term) {
		if (term instanceof final ApplicationTerm minus && "-".equals(minus.getFunction().getName())
				&& minus.getParameters().length == 1) {
			return constantOf(minus.getParameters()[0]);
		}
		if (!(term instanceof final ConstantTerm constant)) {
			return null;
		}
		final Object value = constant.getValue();
		if (value instanceof final BigInteger integer) {
			return integer.abs();
		}
		return value instanceof final Rational rational && rational.isIntegral() ? rational.numerator().abs() : null;
	}

	/** @return the elements that {@code term} reads, of arrays that are variables of the state */
	private Set<Access> accesses(final Term term) {
		final Set<Access> result = new LinkedHashSet<>();
		forEachSubterm(term, subterm -> {
			if (isRead(subterm) && subterm instanceof final ApplicationTerm select
					&& select.getParameters()[0] instanceof final TermVariable array && mStateVars.contains(array)
					&& isOverState(select.getParameters()[1])) {
				result.add(new Access(array, select.getParameters()[1]));
			}
		});
		return result;
	}

	private static boolean isWrite(final Term term) {
		return term instanceof final ApplicationTerm store && "store".equals(store.getFunction().getName())
				&& isSupportedArray(store.getSort());
	}

	private static boolean isRead(final Term term) {
		return term instanceof final ApplicationTerm select && "select".equals(select.getFunction().getName())
				&& isSupportedArray(select.getParameters()[0].getSort());
	}

	/** One integer index, no array as element. */
	private static boolean isSupportedArray(final Sort sort) {
		return sort.isArraySort() && SmtSortUtils.isIntSort(sort.getArguments()[0])
				&& !sort.getArguments()[1].isArraySort();
	}

	private boolean isOverState(final Term term) {
		return mStateVars.containsAll(Arrays.asList(term.getFreeVars()));
	}

	/**
	 * @param formula
	 *            the step over the term variables of the program variables before it; everything else is a variable that
	 *            is not one of the state
	 */
	private record Step(Term formula, Set<TermVariable> assigned) {
	}

	private Step step(final int from, final int to) {
		if (!mServices.getProgressMonitorService().continueProcessing()) {
			throw new ToolchainCanceledException(ArrayElementCandidates.class, "composing a step");
		}
		final UnmodifiableTransFormula tf = mComposer.between(from, to);
		if (tf == null) {
			return null;
		}
		final Map<Term, Term> substitution = new HashMap<>();
		for (final Map.Entry<IProgramVar, TermVariable> in : tf.getInVars().entrySet()) {
			if (!in.getKey().isOldvar()) {
				substitution.put(in.getValue(), in.getKey().getTermVariable());
			}
		}
		final Set<TermVariable> assigned = new LinkedHashSet<>();
		PcTransitionSystem.assignedVars(tf).forEach(pv -> assigned.add(pv.getTermVariable()));
		return new Step(PureSubstitution.apply(mMgdScript, substitution, expand(tf.getFormula())), assigned);
	}

	private static Term expand(final Term term) {
		return new FormulaUnLet(UnletType.EXPAND_DEFINITIONS).unlet(term);
	}

	/** Every subterm once, also below quantifiers. */
	private static void forEachSubterm(final Term term, final Consumer<Term> consumer) {
		final Set<Term> seen = new HashSet<>();
		final Deque<Term> open = new ArrayDeque<>();
		open.add(term);
		while (!open.isEmpty()) {
			final Term next = open.poll();
			if (!seen.add(next)) {
				continue;
			}
			consumer.accept(next);
			if (next instanceof final ApplicationTerm application) {
				open.addAll(Arrays.asList(application.getParameters()));
			} else if (next instanceof final QuantifiedFormula quantified) {
				open.add(quantified.getSubformula());
			} else if (next instanceof final AnnotatedTerm annotated) {
				open.add(annotated.getSubterm());
			}
		}
	}

	// ------------------------------------------------------------------------------------------------------------
	// The graph of the pc values
	// ------------------------------------------------------------------------------------------------------------

	/** @return the pc values from which FINAL can be reached, without INIT and FINAL */
	private Set<Integer> pcs() {
		final Set<Integer> result = new LinkedHashSet<>();
		final Deque<Integer> open = new ArrayDeque<>(mComposer.predecessors(PcTransitionSystem.FINAL));
		while (!open.isEmpty()) {
			final int pc = open.poll();
			if (pc != PcTransitionSystem.INIT && result.add(pc)) {
				open.addAll(mComposer.predecessors(pc));
			}
		}
		return result;
	}

	private List<Integer> successors(final int pc) {
		return pcs().stream().filter(to -> mComposer.predecessors(to).contains(pc)).toList();
	}

	/** @return the maximal sets of pc values that lie on a common cycle; the pc values of nested loops are together */
	private Collection<Set<Integer>> cycles() {
		final Map<Integer, Set<Integer>> before = new LinkedHashMap<>();
		for (final int pc : pcs()) {
			final Set<Integer> seen = new LinkedHashSet<>();
			final Deque<Integer> open = new ArrayDeque<>(mComposer.predecessors(pc));
			while (!open.isEmpty()) {
				final int next = open.poll();
				if (seen.add(next)) {
					open.addAll(mComposer.predecessors(next));
				}
			}
			before.put(pc, seen);
		}
		final Set<Set<Integer>> result = new LinkedHashSet<>();
		for (final int pc : before.keySet()) {
			if (before.get(pc).contains(pc)) {
				final Set<Integer> cycle = new LinkedHashSet<>();
				before.keySet().stream().filter(other -> before.get(pc).contains(other) && before.get(other).contains(pc))
						.forEach(cycle::add);
				result.add(cycle);
			}
		}
		return result;
	}
}
