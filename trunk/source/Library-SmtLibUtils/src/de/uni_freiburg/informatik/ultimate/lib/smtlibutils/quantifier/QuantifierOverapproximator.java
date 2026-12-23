/*
 * Copyright (C) 2021 Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 * Copyright (C) 2021 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtils Library.
 *
 * The ULTIMATE ModelCheckerUtils Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtils Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtils Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtils Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtils Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.lib.smtlibutils.quantifier;

import java.util.EnumSet;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SubtermPropertyChecker;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermTransformer;

/**
 * Expects input in NNF, replaces quantified formulas by "true".
 *
 * Only the Boolean structure of the NNF ("and", "or") is a position whose polarity is known. The transformer descends
 * only through it and handles a literal (an atom or a negated atom) as a whole: a literal without a quantified formula
 * stays as it is, whatever its subterms are (e.g., a Bool argument of a function such as
 * {@code (f (not (and a b)))}, which is not a position of the Boolean structure and need not be in NNF). A literal
 * whose atom contains a quantified formula of a replaced kind is replaced as a whole, since the literal is a positive
 * position while the quantified formula inside the atom has no polarity.
 *
 * @author Matthias Heizmann (heizmann@informatik.uni-freiburg.de)
 *
 */
public class QuantifierOverapproximator extends TermTransformer {

	public enum Quantifier {
		EXISTS, FORALL
	}

	private final Script mScript;
	private final Term mReplacement;
	private final EnumSet<Quantifier> mReplacedQuantifiers;

	private QuantifierOverapproximator(final Script script) {
		mScript = script;
		mReplacement = mScript.term("true");
		mReplacedQuantifiers = EnumSet.allOf(Quantifier.class);
	}

	private QuantifierOverapproximator(final Script script, final EnumSet<Quantifier> replacedQuantifiers,
			final Term replacement) {
		mScript = script;
		mReplacement = replacement;
		mReplacedQuantifiers = replacedQuantifiers;
	}

	@Override
	protected void convert(final Term term) {
		if (term instanceof QuantifiedFormula) {
			final QuantifiedFormula quantifiedFormula = (QuantifiedFormula) term;
			if (isReplaced(quantifiedFormula)) {
				setResult(mReplacement);
			} else {
				setResult(term);
			}
			return;
		}
		if (SmtUtils.isFunctionApplication(term, "and") || SmtUtils.isFunctionApplication(term, "or")) {
			super.convert(term);
			return;
		}
		// A literal. Its subterms are no positions of the Boolean structure, hence we do not descend into them.
		if (!new SubtermPropertyChecker(x -> x instanceof QuantifiedFormula && isReplaced((QuantifiedFormula) x))
				.isSatisfiedBySomeSubterm(term)) {
			setResult(term);
			return;
		}
		final Term notArgument = SmtUtils.unzipNot(term);
		final Term atom = notArgument == null ? term : notArgument;
		if (!SmtUtils.isAtomicFormula(atom)) {
			throw new AssertionError("NNF required for sound overapproximation. Not a literal: " + term);
		}
		// The literal is a positive position: replacing it overapproximates (or underapproximates for "false").
		setResult(mReplacement);
	}

	private boolean isReplaced(final QuantifiedFormula quantifiedFormula) {
		switch (quantifiedFormula.getQuantifier()) {
		case QuantifiedFormula.EXISTS:
			return mReplacedQuantifiers.contains(Quantifier.EXISTS);
		case QuantifiedFormula.FORALL:
			return mReplacedQuantifiers.contains(Quantifier.FORALL);
		default:
			throw new AssertionError("Unknown quantifier");
		}
	}

	@Override
	public void convertApplicationTerm(final ApplicationTerm appTerm, final Term[] newArgs) {
		setResult(SmtUtils.convertApplicationTerm(appTerm, newArgs, mScript));
	}

	public static Term apply(final Script script, final Term term) {
		return new QuantifierOverapproximator(script).transform(term);
	}

	public static Term apply(final Script script, final EnumSet<Quantifier> quantifiers, final Term replacement,
			final Term term) {
		return new QuantifierOverapproximator(script, quantifiers, replacement).transform(term);
	}

}
