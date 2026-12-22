/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE ModelCheckerUtilsTest Library.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE ModelCheckerUtilsTest Library is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE ModelCheckerUtilsTest Library. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE ModelCheckerUtilsTest Library, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE ModelCheckerUtilsTest Library grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.modelcheckerutils.smt;

import java.io.File;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.List;
import java.util.stream.Collectors;

import org.junit.Assert;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.LoggingScriptForMainTrackBenchmarks;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.NoopScript;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;

/**
 * The logic that {@link LoggingScriptForMainTrackBenchmarks} writes into a benchmark that uses the SMT-LIB theory of
 * strings: {@code ALL}, also when strings occur only nested in an array sort or only as regular expressions. A
 * benchmark without strings keeps its specific logic. {@link NoopScript} answers unknown, so every check is written.
 * <p>
 * Each written benchmark is also given to {@code z3} (on the path), which must read it without error.
 */
public class StringBenchmarkLogicTest {

	@Rule
	public TemporaryFolder mFolder = new TemporaryFolder();

	@Test
	public void stringVariable() throws IOException, InterruptedException {
		final List<String> lines = dump(new String[][] { { "s", "String" } }, "(= (str.len s) 3)");
		Assert.assertTrue(lines.toString(), lines.contains("(set-logic ALL)"));
	}

	@Test
	public void arraysOfStringsWithoutSelect() throws IOException, InterruptedException {
		final List<String> lines =
				dump(new String[][] { { "a", "(Array Int String)" }, { "b", "(Array Int String)" } }, "(= a b)");
		Assert.assertTrue(lines.toString(), lines.contains("(set-logic ALL)"));
	}

	@Test
	public void regularExpressionWithStringLiteral() throws IOException, InterruptedException {
		final List<String> lines = dump(new String[][] { { "x", "Int" } },
				"(and (> x 0) (str.in_re (str.from_int x) (re.* (str.to_re \"1\"))))");
		Assert.assertTrue(lines.toString(), lines.contains("(set-logic ALL)"));
	}

	@Test
	public void withoutStringsKeepsSpecificLogic() throws IOException, InterruptedException {
		final List<String> lines = dump(new String[][] { { "x", "Int" } }, "(= (+ x 1) 2)");
		Assert.assertTrue(lines.toString(), lines.contains("(set-logic QF_LIA)"));
	}

	/**
	 * Declares the constants (name and sort), asserts the term, checks it, and returns the lines of the benchmark
	 * written, after z3 has read it without error.
	 */
	private List<String> dump(final String[][] constants, final String term) throws IOException, InterruptedException {
		final File dir = mFolder.newFolder();
		final Script noop = new NoopScript();
		final Script script = new LoggingScriptForMainTrackBenchmarks(noop, "dump", dir.getAbsolutePath());
		script.setLogic(Logics.ALL);
		for (final String[] constant : constants) {
			final Sort sort = sort(script, constant[1]);
			script.declareFun(constant[0], Script.EMPTY_SORT_ARRAY, sort);
		}
		script.assertTerm(TermParseUtils.parseTerm(script, term));
		script.checkSat();
		final File file = new File(dir, "dump_0.smt2");
		Assert.assertTrue("no benchmark written", file.exists());
		final Process z3 = new ProcessBuilder("z3", "-smt2", file.getAbsolutePath()).redirectErrorStream(true).start();
		final String output = new String(z3.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
		z3.waitFor();
		Assert.assertFalse(output, output.contains("error"));
		return Files.readAllLines(file.toPath()).stream().map(String::trim).collect(Collectors.toList());
	}

	/** A sort name, or {@code (Array <index> <value>)} with sort names. */
	private static Sort sort(final Script script, final String spec) {
		if (spec.startsWith("(Array ")) {
			final String[] names = spec.substring(7, spec.length() - 1).split(" ");
			return script.sort("Array", script.sort(names[0]), script.sort(names[1]));
		}
		return script.sort(spec);
	}
}
