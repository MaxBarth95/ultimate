/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of SMTInterpol.
 *
 * SMTInterpol is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * SMTInterpol is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with SMTInterpol.  If not, see <http://www.gnu.org/licenses/>.
 */
package de.uni_freiburg.informatik.ultimate.logic;

import org.junit.Assert;
import org.junit.Test;
import org.junit.runner.RunWith;
import org.junit.runners.JUnit4;

/**
 * Tests {@link StringLiterals} and the canonical string literals of {@link Theory}.
 */
@RunWith(JUnit4.class)
public class StringLiteralsTest {

	private static int[] cps(final int... codePoints) {
		return codePoints;
	}

	private static void assertDecodes(final String text, final int... expected) {
		Assert.assertArrayEquals(text, expected, StringLiterals.decode(text));
	}

	@Test
	public void decodesPlainText() {
		assertDecodes("");
		assertDecodes("ab", 'a', 'b');
		assertDecodes("a\"b", 'a', '"', 'b');
	}

	@Test
	public void decodesBracedEscapes() {
		assertDecodes("\\u{41}", 0x41);
		assertDecodes("\\u{0}", 0);
		assertDecodes("\\u{00041}", 0x41);
		assertDecodes("\\u{1f600}", 0x1f600);
		assertDecodes("\\u{2ffff}", 0x2ffff);
		assertDecodes("\\u{2FFFF}", 0x2ffff);
		// a surrogate pair written as two escapes is two characters of the theory
		assertDecodes("\\u{d83d}\\u{de00}", 0xd83d, 0xde00);
	}

	@Test
	public void decodesUnbracedEscapes() {
		assertDecodes("\\u0041", 0x41);
		assertDecodes("\\u00e9x", 0xe9, 'x');
		// three digits are no escape
		assertDecodes("\\u041", '\\', 'u', '0', '4', '1');
	}

	@Test
	public void keepsWhatIsNoEscape() {
		// six digits, a value above 0x2FFFF, no digits, no closing brace, no u
		assertDecodes("\\u{10FFFF}", '\\', 'u', '{', '1', '0', 'F', 'F', 'F', 'F', '}');
		assertDecodes("\\u{30000}", '\\', 'u', '{', '3', '0', '0', '0', '0', '}');
		assertDecodes("\\u{}", '\\', 'u', '{', '}');
		assertDecodes("\\u{41", '\\', 'u', '{', '4', '1');
		assertDecodes("\\x", '\\', 'x');
		assertDecodes("\\", '\\');
		assertDecodes("\\\\", '\\', '\\');
		assertDecodes("\\U{41}", '\\', 'U', '{', '4', '1', '}');
	}

	@Test
	public void readsAnEscapeOnce() {
		// the backslash that the escape u{5c} yields does not start another escape
		assertDecodes("\\u{5c}u{d800}", '\\', 'u', '{', 'd', '8', '0', '0', '}');
		assertDecodes("\\u{5c}u0041", '\\', 'u', '0', '0', '4', '1');
	}

	@Test
	public void readsAsciiControlCharactersAsThemselves() {
		assertDecodes("a\tb\u007f", 'a', '\t', 'b', 0x7f);
	}

	@Test
	public void rejectsCharactersOutsideAscii() {
		for (final String text : new String[] { "\u00e9", "a\u00e9", "\ud83d\ude00", "\u0080" }) {
			try {
				StringLiterals.decode(text);
				Assert.fail("accepted " + text);
			} catch (final SMTLIBException e) {
				Assert.assertTrue(e.getMessage(), e.getMessage().contains("outside ASCII"));
			}
		}
	}

	@Test
	public void encodesCanonically() {
		Assert.assertEquals("", StringLiterals.encode(cps()));
		Assert.assertEquals("a\"b ~", StringLiterals.encode(cps('a', '"', 'b', ' ', '~')));
		Assert.assertEquals("\\u{5c}", StringLiterals.encode(cps('\\')));
		Assert.assertEquals("\\u{0}\\u{9}\\u{1f}\\u{7f}\\u{e9}\\u{1f600}\\u{2ffff}",
				StringLiterals.encode(cps(0, 9, 0x1f, 0x7f, 0xe9, 0x1f600, 0x2ffff)));
	}

	@Test(expected = IllegalArgumentException.class)
	public void encodeRejectsCharactersOutsideTheTheory() {
		StringLiterals.encode(cps(0x30000));
	}

	@Test
	public void encodeThenDecodeIsIdentity() {
		final int[] all = new int[0x300];
		for (int i = 0; i < 0x200; i++) {
			all[i] = i;
		}
		for (int i = 0; i < 0x100; i++) {
			all[0x200 + i] = StringLiterals.MAX_CODE_POINT - i;
		}
		Assert.assertArrayEquals(all, StringLiterals.decode(StringLiterals.encode(all)));
	}

	@Test
	public void decodeThenEncodeIsIdempotent() {
		for (final String text : new String[] { "\\u{5c}u{d800}", "a\"b", "\\u0041\\u{10FFFF}\\", "\\u{d83d}\\u{de00}",
				"x\ty" }) {
			final String canonical = StringLiterals.encode(StringLiterals.decode(text));
			Assert.assertEquals(text, canonical, StringLiterals.encode(StringLiterals.decode(canonical)));
		}
	}

	@Test
	public void canonicalKeepsACanonicalLiteral() {
		final QuotedObject literal = new QuotedObject("ab", true);
		Assert.assertSame(literal, StringLiterals.canonical(literal));
	}

	@Test
	public void canonicalUsesSmtlib25Syntax() {
		final QuotedObject literal = StringLiterals.canonical(new QuotedObject("a\"b", false));
		Assert.assertTrue(literal.isSMTLIB25());
		Assert.assertEquals("\"a\"\"b\"", literal.toString());
	}

	@Test
	public void quotedObjectsWithTheSameValueAreEqual() {
		final QuotedObject a = new QuotedObject("ab", true);
		final QuotedObject b = new QuotedObject(new String("ab"), true);
		Assert.assertEquals(a, b);
		Assert.assertEquals(a.hashCode(), b.hashCode());
		Assert.assertNotEquals(a, new QuotedObject("ab", false));
		Assert.assertNotEquals(a, new QuotedObject("ba", true));
		Assert.assertNotEquals(a, "ab");
	}

	private static Script stringScript() {
		final Script script = new NoopScript();
		script.setLogic(Logics.ALL);
		return script;
	}

	@Test
	public void equalStringsAreTheSameTerm() {
		final Script script = stringScript();
		final Term a = script.string(new QuotedObject("A", true));
		Assert.assertSame(a, script.string(new QuotedObject("\\u{41}", true)));
		Assert.assertSame(a, script.string(new QuotedObject("\\u0041", true)));
		Assert.assertSame(a, script.string(new QuotedObject("\\u{00041}", true)));
		Assert.assertSame(a, script.string(new QuotedObject(new String("A"), false)));
		Assert.assertNotSame(a, script.string(new QuotedObject("\\u{61}", true)));
		Assert.assertSame(script.string(new QuotedObject("\\u{5c}", true)),
				script.string(new QuotedObject("\\", true)));
	}

	@Test
	public void differentStringsAreDifferentTerms() {
		final Script script = stringScript();
		Assert.assertNotSame(script.string(new QuotedObject("\\u{d83d}\\u{de00}", true)),
				script.string(new QuotedObject("\\u{1f600}", true)));
		Assert.assertNotSame(script.string(new QuotedObject("\\u{5c}u{41}", true)),
				script.string(new QuotedObject("A", true)));
	}

	@Test
	public void theoryPrintsCanonicalLiterals() {
		final Script script = stringScript();
		Assert.assertEquals("\"A\"", script.string(new QuotedObject("\\u{41}", true)).toString());
		Assert.assertEquals("\"a\"\"b\"", script.string(new QuotedObject("a\"b", true)).toString());
		Assert.assertEquals("\"\\u{5c}u{d800}\"", script.string(new QuotedObject("\\u{5c}u{d800}", true)).toString());
		Assert.assertEquals("\"\\u{e9}\\u{1f600}\"",
				script.string(new QuotedObject("\\u{E9}\\u{1F600}", true)).toString());
		Assert.assertEquals("\"\\u{5c}u{10FFFF}\"", script.string(new QuotedObject("\\u{10FFFF}", true)).toString());
	}

	@Test(expected = SMTLIBException.class)
	public void theoryRejectsRawCharactersOutsideAscii() {
		stringScript().string(new QuotedObject("caf\u00e9", true));
	}

	@Test
	public void literalsInOtherSortsStayAsTheyAre() {
		final Script script = stringScript();
		final QuotedObject annotation = new QuotedObject("caf\u00e9 \\u{41}", true);
		final Term annotated = script.annotate(script.term("true"), new Annotation(":note", annotation));
		Assert.assertSame(annotation, ((AnnotatedTerm) annotated).getAnnotations()[0].getValue());
	}
}
