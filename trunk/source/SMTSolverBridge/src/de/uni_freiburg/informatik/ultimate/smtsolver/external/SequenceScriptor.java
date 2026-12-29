/*
 * Copyright (C) 2026 Max Barth (Max.Barth@lmu.de)
 * Copyright (C) 2026 LMU Munich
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
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * A {@link Scriptor} for Z3 that interprets the sequences of Strata, a declared sort {@code Sequence} whose operations
 * are described by quantified axioms, as sequences of Z3 ({@code Seq}). Z3 can give a model of its own sequences, but
 * hardly one of quantified axioms.
 * <p>
 * Soundness: The formula has a model if it has one in which the operations are the ones of Z3. An axiom is not sent only
 * if Z3 proves that it follows from this interpretation and from the formulas that are already asserted; all others are
 * sent. So a model that Z3 finds is a model of all axioms, whether or not the definitions below are the intended ones.
 * The converse does not hold, there may be other interpretations. Hence this script never answers {@code unsat}, but
 * {@code unknown} instead.
 * <p>
 * Operations that are not known here stay declared functions, and their axioms are sent.
 */
public class SequenceScriptor extends Scriptor {

	public static final String SEQUENCE_SORT = "Sequence";

	/**
	 * Name of an operation for one sort of elements, e.g., {@code $__mono#Sequence.length#int}.
	 */
	private static final Pattern OPERATION = Pattern.compile("\\$__mono#Sequence\\.([^#]+)#.*");

	private final ILogger mLogger;
	private final Set<String> mInterpretedFunctions = new HashSet<>();
	private int mProvedAxioms = 0;
	private int mSentAxioms = 0;

	/**
	 * @see Scriptor#Scriptor(String, ILogger, IUltimateServiceProvider, String, String)
	 */
	public SequenceScriptor(final String command, final ILogger logger, final IUltimateServiceProvider services,
			final String solverName, final String fullPathOfDumpedLogFile) throws IOException {
		super(command, logger, services, solverName, fullPathOfDumpedLogFile);
		mLogger = logger;
	}

	@Override
	protected String buildDeclareSort(final String sort, final int arity) {
		if (sort.equals(SEQUENCE_SORT) && arity == 1) {
			return "(define-sort " + SEQUENCE_SORT + " (T) (Seq T))";
		}
		return super.buildDeclareSort(sort, arity);
	}

	@Override
	protected String buildDeclareFun(final String fun, final Sort[] paramSorts, final Sort resultSort) {
		final Matcher matcher = OPERATION.matcher(fun);
		final String definition = matcher.matches() ? getDefinition(matcher.group(1), paramSorts, resultSort) : null;
		if (definition == null) {
			return super.buildDeclareFun(fun, paramSorts, resultSort);
		}
		mInterpretedFunctions.add(fun);
		final StringBuilder sb = new StringBuilder("(define-fun ").append(PrintTerm.quoteIdentifier(fun)).append(" (");
		for (int i = 0; i < paramSorts.length; i++) {
			sb.append("(a").append(i).append(' ').append(paramSorts[i]).append(')');
		}
		return sb.append(") ").append(resultSort).append(' ').append(definition).append(')').toString();
	}

	/**
	 * @return the operation for parameters {@code a0}, {@code a1}, ..., or null if there is no operation with this name
	 *         and signature
	 */
	private static String getDefinition(final String operation, final Sort[] params, final Sort result) {
		final Sort seq = params.length == 0 ? result : params[0];
		if (!seq.getName().equals(SEQUENCE_SORT)) {
			return null;
		}
		final Sort elem = seq.getArguments()[0];
		final Sort intSort = seq.getTheory().getSort("Int");
		final Sort boolSort = seq.getTheory().getBooleanSort();
		return switch (operation) {
		case "empty" -> has(params, result, seq) ? "(as seq.empty " + seq + ")" : null;
		case "length" -> has(params, result, intSort, seq) ? "(seq.len a0)" : null;
		case "select", "select!" -> has(params, result, elem, seq, intSort) ? "(seq.nth a0 a1)" : null;
		case "build" -> has(params, result, seq, seq, elem) ? "(seq.++ a0 (seq.unit a1))" : null;
		case "append" -> has(params, result, seq, seq, seq) ? "(seq.++ a0 a1)" : null;
		case "contains" -> has(params, result, boolSort, seq, elem) ? "(seq.contains a0 (seq.unit a1))" : null;
		case "take", "take!" -> has(params, result, seq, seq, intSort) ? "(seq.extract a0 0 a1)" : null;
		case "drop", "drop!" -> has(params, result, seq, seq, intSort) ? "(seq.extract a0 a1 (- (seq.len a0) a1))"
				: null;
		case "update", "update!" -> has(params, result, seq, seq, intSort, elem)
				? "(ite (and (<= 0 a1) (< a1 (seq.len a0))) (seq.++ (seq.extract a0 0 a1) (seq.unit a2) "
						+ "(seq.extract a0 (+ a1 1) (- (seq.len a0) (+ a1 1)))) a0)"
				: null;
		default -> null;
		};
	}

	private static boolean has(final Sort[] params, final Sort result, final Sort expectedResult,
			final Sort... expectedParams) {
		return result == expectedResult && List.of(params).equals(List.of(expectedParams));
	}

	/**
	 * Asserts the conjuncts one by one, but not the quantified ones that Z3 proves.
	 */
	@Override
	public LBool assertTerm(final Term term) throws SMTLIBException {
		if (term instanceof final ApplicationTerm app && app.getFunction().isIntern()
				&& app.getFunction().getName().equals("and")) {
			for (final Term conjunct : app.getParameters()) {
				assertTerm(conjunct);
			}
			return LBool.UNKNOWN;
		}
		if (isQuantifiedAxiomOfSequences(term)) {
			if (isProved(term)) {
				mProvedAxioms++;
				return LBool.UNKNOWN;
			}
			mSentAxioms++;
		}
		return super.assertTerm(term);
	}

	private boolean isProved(final Term axiom) {
		push(1);
		try {
			super.assertTerm(getTheory().term("not", axiom));
			return super.checkSat() == LBool.UNSAT;
		} finally {
			pop(1);
		}
	}

	/**
	 * @return whether the term has a quantifier and an interpreted operation. The other terms do not get easier to prove
	 *         by the interpretation.
	 */
	private boolean isQuantifiedAxiomOfSequences(final Term term) {
		return BvIntConversionDetector.contains(QuantifiedFormula.class::isInstance, term)
				&& BvIntConversionDetector.contains(t -> t instanceof ApplicationTerm
						&& mInterpretedFunctions.contains(((ApplicationTerm) t).getFunction().getName()), term);
	}

	@Override
	public LBool checkSat() throws SMTLIBException {
		mLogger.info("Interpreting %s operations on sequences, proved %s of %s quantified axioms",
				mInterpretedFunctions.size(), mProvedAxioms, mProvedAxioms + mSentAxioms);
		return unsatToUnknown(super.checkSat());
	}

	@Override
	public LBool checkSatAssuming(final Term... assumptions) throws SMTLIBException {
		return unsatToUnknown(super.checkSatAssuming(assumptions));
	}

	private LBool unsatToUnknown(final LBool answer) {
		if (answer == LBool.UNSAT) {
			mLogger.info("No model with sequences of Z3, but there may be one with other sequences");
			return LBool.UNKNOWN;
		}
		return answer;
	}

	@Override
	public Term[] getUnsatCore() {
		throw new UnsupportedOperationException("The interpretation of sequences gives no proof of unsatisfiability");
	}
}
