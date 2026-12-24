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

import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.DataType;
import de.uni_freiburg.informatik.ultimate.logic.FunctionSymbol;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Prints terms like {@link PrintTerm}, but writes the conversions between bit-vectors and integers, {@code bv2nat} and
 * {@code (_ nat2bv n)}, under the names of one solver, and for Z3 the testers of datatypes {@code ((_ is C) t)} with the
 * signature of the constructor, {@code ((_ is (C (argument sorts) sort)) t)}. If the datatype of {@code C} has parameters,
 * Z3 (4.15) rejects {@code (_ is C)} as ambiguous when the datatype is used at two sorts, and it knows neither
 * {@code (_ is C)} nor {@code is-C} before some command has named the sort of {@code t}, e.g. in
 * {@code (is-MkPair (MkPair 1 1))}. The signature names the sort. Like {@link PrintTerm}, it is not recursive, and it
 * costs two checks per subterm.
 *
 * @author Max Barth (Max.Barth@lmu.de)
 */
public class BvIntConversionPrintTerm extends PrintTerm {

	private final BvIntConversionDialect mDialect;
	private final String mSolver;
	private final boolean mTestersWithSignature;

	/**
	 * @param dialect
	 *            the names the solver uses, or null if the solver is not known yet: then printing a conversion is an
	 *            error, since the solver should have been identified before
	 * @param solver
	 *            the solver, for error messages
	 * @param testersWithSignature
	 *            whether to write the tester {@code (_ is C)} with the signature of {@code C}
	 */
	public BvIntConversionPrintTerm(final BvIntConversionDialect dialect, final String solver,
			final boolean testersWithSignature) {
		mDialect = dialect;
		mSolver = solver;
		mTestersWithSignature = testersWithSignature;
	}

	@Override
	protected void walkTerm(final Term term) {
		if (mTestersWithSignature && BvIntConversionDetector.isTester(term)) {
			final ApplicationTerm app = (ApplicationTerm) term;
			printApplication(testerWithSignature(app), app);
			return;
		}
		if (!BvIntConversionDetector.isConversion(term)) {
			super.walkTerm(term);
			return;
		}
		if (mDialect == null) {
			throw new IllegalStateException(mSolver + ": " + term.toStringDirect()
					+ " was to be printed before the solver's names of bv2nat and nat2bv were known");
		}
		final ApplicationTerm app = (ApplicationTerm) term;
		final FunctionSymbol fun = app.getFunction();
		final String function;
		if (fun.getName().equals(BvIntConversionDialect.BV2NAT)) {
			function = mDialect.getBv2NatName();
		} else {
			function = "(_ " + mDialect.getNat2BvName() + " " + fun.getIndices()[0] + ")";
		}
		printApplication(function, app);
	}

	/**
	 * @return {@code (_ is (C (argument sorts) sort))}, with the sorts of {@code C} at the sort of the tested term
	 */
	private static String testerWithSignature(final ApplicationTerm tester) {
		final Sort sort = tester.getParameters()[0].getSort().getRealSort();
		final String name = tester.getFunction().getIndices()[0];
		final DataType datatype = (DataType) sort.getSortSymbol();
		final StringBuilder sb = new StringBuilder("(_ is (").append(PrintTerm.quoteIdentifier(name)).append(" (");
		String separator = "";
		for (final Sort argument : datatype.getConstructor(name).getArgumentSorts()) {
			sb.append(separator).append(
					datatype.getSortVariables() == null ? argument : argument.mapSort(sort.getArguments()));
			separator = " ";
		}
		return sb.append(") ").append(sort).append("))").toString();
	}

	private void printApplication(final String function, final ApplicationTerm app) {
		// as ApplicationTerm.toStringHelper, with another name of the function
		final Term[] args = app.getParameters();
		mTodo.addLast(")");
		for (int i = args.length - 1; i >= 0; i--) {
			mTodo.addLast(args[i]);
			mTodo.addLast(" ");
		}
		mTodo.addLast(function);
		mTodo.addLast("(");
	}
}
