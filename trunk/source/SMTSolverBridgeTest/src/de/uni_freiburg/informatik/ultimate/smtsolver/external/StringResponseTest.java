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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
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
import java.io.StringReader;
import java.util.List;
import java.util.Map;

import org.junit.Assert;
import org.junit.Before;
import org.junit.Test;

import com.github.jhoenicke.javacup.runtime.SimpleSymbolFactory;
import com.github.jhoenicke.javacup.runtime.Symbol;

import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.QuotedObject;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Script.LBool;
import de.uni_freiburg.informatik.ultimate.logic.Term;

/**
 * Reads answers of z3 4.15.4, cvc5 1.4.2 and MathSAT 5.6.17 that contain strings, copied verbatim from the solvers:
 * string values in SMT-LIB 2.6 syntax, and error messages, which each solver quotes in its own way.
 */
public class StringResponseTest {

	private static final char DEL = 0x7f;

	/**
	 * The canonical literal of the value of s in both answers: q, a quote, the characters 0, backslash, 0xc3, 0xa9,
	 * DEL and backslash.
	 */
	private static final String Q_VALUE = "q\"\\u{0}\\u{5c}\\u{c3}\\u{a9}\\u{7f}\\u{5c}";

	private Script mScript;

	@Before
	public void setUp() {
		mScript = new NoopScript();
		mScript.setLogic(Logics.ALL);
		mScript.declareFun("s", Script.EMPTY_SORT_ARRAY, mScript.sort("String"));
	}

	/**
	 * A reader of solver answers, as {@link Executor} reads them, from a fixed text.
	 */
	private final class Answers {
		private final Lexer mLexer;

		Answers(final String text) {
			mLexer = new Lexer(new StringReader(text));
			mLexer.setSymbolFactory(new SimpleSymbolFactory());
		}

		Object parse(final int what) throws Exception {
			final List<Symbol> answer = Executor.parseSexpr(mLexer);
			answer.add(0, new Symbol(what));
			final Parser parser = new Parser();
			parser.setScript(mScript);
			parser.setAnswer(answer);
			return parser.parse().value;
		}

		@SuppressWarnings("unchecked")
		Map<Term, Term> getValue() throws Exception {
			return (Map<Term, Term>) parse(LexerSymbols.GETVALUE);
		}

		String error() throws Exception {
			try {
				parse(LexerSymbols.SUCCESS);
			} catch (final SMTLIBException e) {
				return e.getMessage();
			}
			Assert.fail("no error");
			return null;
		}
	}

	private Term string(final String canonical) {
		return mScript.string(new QuotedObject(canonical, true));
	}

	private Term term(final String text) {
		return TermParseUtils.parseTerm(mScript, text);
	}

	@Test
	public void z3StringValue() throws Exception {
		// z3 writes a quote as two quotes, and a backslash and DEL as they are
		final Map<Term, Term> values = new Answers("((s \"q\"\"\\u{0}\\\\u{c3}\\u{a9}" + DEL + "\\\"))\n").getValue();
		Assert.assertSame(string(Q_VALUE), values.get(mScript.term("s")));
	}

	@Test
	public void cvc5StringValue() throws Exception {
		final Map<Term, Term> values =
				new Answers("((s \"q\"\"\\u{0}\\u{5c}\\u{c3}\\u{a9}\\u{7f}\\u{5c}\"))\n").getValue();
		Assert.assertSame(string(Q_VALUE), values.get(mScript.term("s")));
	}

	@Test
	public void z3AndCvc5ValuesOfSingleCharacters() throws Exception {
		final String z3 = "(((str.from_code 34) \"\"\"\")\n ((str.from_code 92) \"\\\")\n"
				+ " ((str.++ \"\\u{5c}\" \"u{41}\") \"\\u{5c}u{41}\"))\n";
		final String cvc5 = "(((str.from_code 34) \"\"\"\") ((str.from_code 92) \"\\u{5c}\")"
				+ " ((str.++ \"\\u{5c}\" \"u{41}\") \"\\u{5c}u{41}\"))\n";
		for (final String answer : new String[] { z3, cvc5 }) {
			final Map<Term, Term> values = new Answers(answer).getValue();
			Assert.assertEquals(answer, 3, values.size());
			Assert.assertSame(answer, string("\""), values.get(term("(str.from_code 34)")));
			Assert.assertSame(answer, string("\\u{5c}"), values.get(term("(str.from_code 92)")));
			Assert.assertSame(answer, string("\\u{5c}u{41}"), values.get(term("(str.++ \"\\u{5c}\" \"u{41}\")")));
		}
	}

	@Test
	public void termsWithLiterals() {
		Assert.assertSame(term("(str.++ \"A\" \"A\")"), term("(str.++ \"\\u{41}\" \"\\u0041\")"));
		Assert.assertSame(string("a\"b"), term("\"a\"\"b\""));
		Assert.assertSame(string(""), term("\"\""));
		// SMT-LIB 2.0 escapes are no escapes in 2.6
		Assert.assertSame(string("a\\u{5c}\\u{5c}b"), term("\"a\\\\b\""));
		Assert.assertEquals("(str.++ \"a\"\"b\" \"\\u{5c}u{41}\")", term("(str.++ \"a\"\"b\" \"\\u{5c}u{41}\")").toString());
	}

	@Test(expected = SMTLIBException.class)
	public void rawCharacterOutsideAsciiIsRejected() {
		term("\"caf\u00e9\"");
	}

	@Test
	public void infoStrings() throws Exception {
		final Answers answers = new Answers("(:name \"Z3\")\n(:version \"4.15.4 - build hashcode 745087e\")\n"
				+ "(:name \"cvc5\")\n(:version \"1.4.2\")\n");
		for (final String expected : new String[] { "\"Z3\"", "\"4.15.4 - build hashcode 745087e\"", "\"cvc5\"",
				"\"1.4.2\"" }) {
			final Object[] info = (Object[]) answers.parse(LexerSymbols.GETINFO);
			Assert.assertEquals(expected, info[0].toString());
		}
	}

	@Test
	public void z3ErrorMessages() throws Exception {
		// z3 writes a quote in a message as \" and a backslash as it is, and goes on after an error
		final Answers answers = new Answers("(error \"line 3 column 8: unknown constant x\\\"y\")\n"
				+ "(error \"line 4 column 8: unknown constant a\\b\")\n" + "(error \"unknown constant x\\\"\")\n"
				+ "(error \"unknown constant a\\\")\n" + "sat\n");
		Assert.assertEquals("line 3 column 8: unknown constant x\"y", answers.error());
		Assert.assertEquals("line 4 column 8: unknown constant a\\b", answers.error());
		Assert.assertEquals("unknown constant x\"", answers.error());
		Assert.assertEquals("unknown constant a\\", answers.error());
		Assert.assertEquals(LBool.SAT, answers.parse(LexerSymbols.CHECKSAT));
	}

	@Test
	public void cvc5AndMathsatErrorMessages() throws Exception {
		// cvc5 and MathSAT write quotes and backslashes in a message as they are
		final Answers answers =
				new Answers("(error \"Parse Error: <stdin>:3.9: Symbol 'x\"y' not declared as a variable\")\n"
						+ "(error \"unknown symbol: x\"y (line: 3)\")\n" + "(error \"unknown symbol: a\\b (line: 4)\")\n"
						+ "(error \"Parse Error: <stdin>:2.18: Subexpressions must have the same type:\n"
						+ "Equation: (= 1 x)\nType 1: Int\nType 2: String\n\")\n" + "(error \"quote at the end \"\")\n"
						+ "sat\n");
		Assert.assertEquals("Parse Error: <stdin>:3.9: Symbol 'x\"y' not declared as a variable", answers.error());
		Assert.assertEquals("unknown symbol: x\"y (line: 3)", answers.error());
		Assert.assertEquals("unknown symbol: a\\b (line: 4)", answers.error());
		Assert.assertEquals("Parse Error: <stdin>:2.18: Subexpressions must have the same type:\n"
				+ "Equation: (= 1 x)\nType 1: Int\nType 2: String\n", answers.error());
		Assert.assertEquals("quote at the end \"", answers.error());
		Assert.assertEquals(LBool.SAT, answers.parse(LexerSymbols.CHECKSAT));
	}

	@Test
	public void symbolNamedLikeErrorIsNoErrorMessage() throws IOException {
		final Lexer lexer = new Lexer(new StringReader("(errors \"a\"\"b\")\n"));
		lexer.setSymbolFactory(new SimpleSymbolFactory());
		final List<Symbol> sexpr = Executor.parseSexpr(lexer);
		Assert.assertEquals(4, sexpr.size());
		Assert.assertEquals(LexerSymbols.STRING, sexpr.get(2).sym);
		Assert.assertEquals("a\"b", sexpr.get(2).value);
	}
}
