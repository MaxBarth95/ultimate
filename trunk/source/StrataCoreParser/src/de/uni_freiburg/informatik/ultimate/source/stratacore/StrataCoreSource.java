/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCoreParser plug-in.
 *
 * The ULTIMATE StrataCoreParser plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCoreParser plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCoreParser plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCoreParser plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCoreParser plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacore;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.CompletableFuture;
import java.util.stream.Stream;

import com.google.gson.JsonElement;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;
import com.google.gson.JsonParser;

import de.uni_freiburg.informatik.ultimate.boogie.ast.Declaration;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Statement;
import de.uni_freiburg.informatik.ultimate.boogie.ast.Unit;
import de.uni_freiburg.informatik.ultimate.boogie.parser.BoogieSymbolFactory;
import de.uni_freiburg.informatik.ultimate.boogie.parser.Lexer;
import de.uni_freiburg.informatik.ultimate.boogie.parser.Parser;
import de.uni_freiburg.informatik.ultimate.core.lib.models.BasePayloadContainer;
import de.uni_freiburg.informatik.ultimate.core.lib.models.WrapperNode;
import de.uni_freiburg.informatik.ultimate.core.lib.results.ExceptionOrErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.SyntaxErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.TimeoutResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.TypeErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.UnsupportedSyntaxResult;
import de.uni_freiburg.informatik.ultimate.core.lib.util.MonitoredProcess;
import de.uni_freiburg.informatik.ultimate.core.lib.util.MonitoredProcess.MonitoredProcessState;
import de.uni_freiburg.informatik.ultimate.core.model.ISource;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelType;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.NameInfo;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.ProcedureInfo;
import de.uni_freiburg.informatik.ultimate.source.stratacore.StrataSourceMap.StrataRange;

/**
 * Reads Strata Core programs ({@code .core.st}). It runs the external exporter strataToBoogie, parses the Boogie
 * program it writes with Ultimate's Boogie parser, and gives every node the location of the Strata construct it was
 * generated from. The result is a Boogie {@link Unit}, so the usual Boogie toolchains (e.g., AutomizerBpl.xml) apply.
 *
 * Errors in the Strata program are reported at their Strata location as {@link SyntaxErrorResult},
 * {@link TypeErrorResult} or {@link UnsupportedSyntaxResult}. A missing exporter, an internal error of the exporter, or
 * Boogie that Ultimate cannot read is reported as {@link ExceptionOrErrorResult}, which Ultimate's overall verdict
 * counts as an error. In each case the toolchain is cancelled.
 *
 * Results are reported in Strata terms: each check carries the name of its Strata obligation
 * ({@link StrataLocationRelocator}), and a {@link StrataBacktranslator} gives counterexamples Strata names.
 */
public class StrataCoreSource implements ISource {

	public static final String FILE_ENDING = ".core.st";

	private static final String BPL_SUFFIX = ".bpl";
	private static final String MAP_SUFFIX = ".map.json";

	private static final int EXIT_OK = 0;
	private static final int EXIT_USER_ERROR = 1;
	private static final int EXIT_UNSUPPORTED = 4;

	/**
	 * Time in milliseconds the exporter may still run after the toolchain was cancelled or timed out.
	 */
	private static final long EXPORTER_GRACE_PERIOD_MS = 200;

	private static final String KIND_SYNTAX = "syntax";
	private static final String KIND_TYPE = "type";
	private static final String KIND_UNSUPPORTED = "unsupported";

	private IUltimateServiceProvider mServices;
	private ILogger mLogger;
	private final List<String> mFileNames;

	/**
	 * The identifier tables and generated statements of the files parsed so far, for the backtranslation.
	 */
	private final Map<String, ProcedureInfo> mProcedures;
	private final Map<String, NameInfo> mGlobals;
	private final Set<Statement> mGenerated;

	public StrataCoreSource() {
		mFileNames = new ArrayList<>();
		mProcedures = new HashMap<>();
		mGlobals = new HashMap<>();
		mGenerated = Collections.newSetFromMap(new IdentityHashMap<>());
	}

	@Override
	public String getPluginID() {
		return Activator.PLUGIN_ID;
	}

	@Override
	public String getPluginName() {
		return Activator.PLUGIN_NAME;
	}

	@Override
	public void init() {
		mFileNames.clear();
		mProcedures.clear();
		mGlobals.clear();
		mGenerated.clear();
	}

	@Override
	public void setServices(final IUltimateServiceProvider services) {
		mServices = services;
		mLogger = services.getLoggingService().getLogger(Activator.PLUGIN_ID);
	}

	@Override
	public IPreferenceInitializer getPreferences() {
		return new StrataCorePreferenceInitializer();
	}

	@Override
	public void finish() {
		// nothing to do
	}

	@Override
	public File[] parseable(final File[] files) {
		return Arrays.stream(files).filter(StrataCoreSource::isParseable).toArray(File[]::new);
	}

	private static boolean isParseable(final File file) {
		return file.getName().endsWith(FILE_ENDING);
	}

	@Override
	public String[] getFileTypes() {
		return new String[] { FILE_ENDING };
	}

	@Override
	public ModelType getOutputDefinition() {
		return new ModelType(getPluginID(), ModelType.Type.AST, mFileNames);
	}

	@Override
	public IElement parseAST(final File[] files) throws IOException {
		final IElement rtr = parseFiles(files);
		if (mServices.getProgressMonitorService().continueProcessing()) {
			mServices.getBacktranslationService().addTranslator(
					new StrataBacktranslator(mLogger, mProcedures, mGlobals, mGenerated));
		}
		return rtr;
	}

	private IElement parseFiles(final File[] files) throws IOException {
		if (files.length > 1) {
			final WrapperNode dirRoot = new WrapperNode(null, null);
			for (final File file : files) {
				dirRoot.addOutgoing(new WrapperNode(dirRoot, parseFile(file)));
			}
			return dirRoot;
		}
		final File file = files[0];
		if (file.isDirectory()) {
			return parseFiles(file.listFiles());
		}
		return parseFile(file);
	}

	private Unit parseFile(final File file) throws IOException {
		final String strataFile = file.getAbsolutePath();
		mLogger.info("Parsing Strata Core file: '" + strataFile + "'");
		mFileNames.add(strataFile);
		final int lineCount = countLines(file.toPath());
		final ILocation fileLocation = StrataSourceMap.getFileLocation(strataFile, lineCount);

		final IPreferenceProvider prefs = mServices.getPreferenceProvider(Activator.PLUGIN_ID);
		final String exporterSetting = prefs.getString(StrataCorePreferenceInitializer.LABEL_EXPORTER_PATH);
		final boolean keepBoogie = prefs.getBoolean(StrataCorePreferenceInitializer.LABEL_KEEP_BOOGIE);

		final File exporter = findExporter(exporterSetting);
		if (exporter == null) {
			return fail(new StrataExporterException("Strata exporter not found: cannot run the Strata to Boogie "
					+ "exporter '" + exporterSetting + "', there is no executable file of that name"
					+ (exporterSetting.indexOf(File.separatorChar) >= 0 ? "" : " on the PATH")
					+ ". Install strataToBoogie (trunk/source/StrataToBoogie) and put it on the PATH, or set the "
					+ "preference '" + StrataCorePreferenceInitializer.LABEL_EXPORTER_PATH + "' of "
					+ Activator.PLUGIN_NAME + "."), fileLocation);
		}

		final Path outDir = keepBoogie ? file.getAbsoluteFile().getParentFile().toPath()
				: Files.createTempDirectory("ultimate-strata-");
		final Path bplFile = outDir.resolve(keepBoogie ? file.getName() + BPL_SUFFIX : "out" + BPL_SUFFIX);
		final Path mapFile = outDir.resolve(bplFile.getFileName() + MAP_SUFFIX);
		boolean deleteOutDir = !keepBoogie;
		try {
			final ExporterRun run = runExporter(exporter, strataFile, bplFile, outDir);
			if (run == null) {
				mServices.getResultService().reportResult(Activator.PLUGIN_ID, new TimeoutResult(Activator.PLUGIN_ID,
						"Timeout or cancellation while running the Strata to Boogie exporter on " + strataFile));
				mServices.getProgressMonitorService().cancelToolchain();
				return emptyUnit(fileLocation);
			}
			if (run.exitCode() != EXIT_OK) {
				return reportExporterErrors(run, strataFile, fileLocation);
			}
			if (keepBoogie) {
				mLogger.info("Generated Boogie program: " + bplFile + " (source map " + mapFile + ")");
			}
			final StrataSourceMap map = StrataSourceMap.read(mapFile, strataFile, lineCount);
			final Unit unit = parseBoogie(bplFile);
			if (unit == null) {
				deleteOutDir = false;
				// The Boogie parser has reported a syntax error at the .bpl location; this is a bug of the exporter.
				return fail(new StrataExporterException("Ultimate's Boogie parser rejected the output of the Strata "
						+ "to Boogie exporter, which is kept in " + bplFile), fileLocation);
			}
			// Only what the program reaches is checked; datatype quantifiers are expanded or inlined (pruning.md).
			// Function-typed variables that are only applied are eliminated (rec-function-params.md).
			// Then datatype operations on constructor terms are evaluated where that makes a formula exact
			// (plans/strata-datatype-terms.md).
			final Unit exact;
			try {
				final Unit reached = StrataFunctionQuantifiers.eliminate(
						StrataReachability.pruneAndExpand(unit, map, mServices, mLogger), mLogger);
				final StrataDatatypeTerms.Result simplified = StrataDatatypeTerms.simplify(reached, map);
				if (simplified.exactFormulas() > 0) {
					mLogger.info("Made " + simplified.exactFormulas() + " formulas with datatype terms exact");
				}
				exact = simplified.unit();
			} catch (final StrataExporterException e) {
				deleteOutDir = false;
				return fail(e, fileLocation);
			}
			// What Ultimate does not support is rejected here, not by the exporter (PLAN.md, "Who supports what"),
			// unless it is over-approximated (OVERAPPROX.md).
			final StrataOverapproximator overapprox = new StrataOverapproximator(
					prefs.getBoolean(StrataCorePreferenceInitializer.LABEL_OVERAPPROXIMATE),
					prefs.getEnum(StrataCorePreferenceInitializer.LABEL_DATATYPE_AXIOMS,
							StrataOverapproximator.DatatypeAxioms.class),
					mLogger);
			final StrataSupportChecker.Result checked = StrataSupportChecker.check(exact, map, overapprox);
			if (!checked.rejections().isEmpty()) {
				for (final StrataSupportChecker.Rejection rejection : checked.rejections()) {
					mLogger.error(rejection.location() + ": " + rejection.message());
					mServices.getResultService().reportResult(Activator.PLUGIN_ID,
							new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, rejection.location(), rejection.message()));
				}
				mServices.getProgressMonitorService().cancelToolchain();
				return emptyUnit(fileLocation);
			}
			final Unit supported;
			try {
				// Function types as maps, lambdas as Strata's definitions (LAMBDAS.md). Then the flags of the
				// over-approximations, on what Ultimate gets (OVERAPPROX.md).
				supported = overapprox.mark(StrataLambdaEncoder.encode(overapprox.dropAxioms(checked.unit())), map);
			} catch (final StrataExporterException e) {
				deleteOutDir = false;
				return fail(e, fileLocation);
			}
			// Axioms after a procedure or lemma get Strata's scope (StrataAxiomScope, AXIOM-SCOPE.md).
			final StrataAxiomScope.Scoped scoped = StrataAxiomScope.encode(supported);
			mGenerated.addAll(StrataLocationRelocator.relocate(scoped.unit(), map));
			mGenerated.addAll(scoped.generated());
			mGenerated.addAll(overapprox.getMarkers());
			mProcedures.putAll(map.getProcedures());
			mGlobals.putAll(map.getGlobals());
			if (prefs.getBoolean(StrataCorePreferenceInitializer.LABEL_CUT_LOOPS)) {
				// After the relocation, so that the copied invariants carry Strata locations and messages.
				try {
					return StrataLoopCutter.cut(scoped.unit());
				} catch (final StrataExporterException e) {
					deleteOutDir = false;
					return fail(e, fileLocation);
				}
			}
			return scoped.unit();
		} finally {
			if (deleteOutDir) {
				deleteRecursively(outDir);
			}
		}
	}

	/**
	 * Runs the exporter.
	 *
	 * @return the exit code and diagnostics, or null if the toolchain was cancelled or timed out meanwhile
	 */
	private ExporterRun runExporter(final File exporter, final String strataFile, final Path bplFile,
			final Path workingDir) throws IOException {
		final String[] command = { exporter.getAbsolutePath(), strataFile, bplFile.toString() };
		mLogger.info("Running the Strata to Boogie exporter: " + String.join(" ", command));
		try (final MonitoredProcess process =
				MonitoredProcess.exec(command, workingDir.toString(), null, mServices)) {
			process.setTerminationAfterTimeout(EXPORTER_GRACE_PERIOD_MS);
			// Read both streams at once, so that neither pipe fills up and blocks the exporter.
			final CompletableFuture<String> stderr =
					CompletableFuture.supplyAsync(() -> readAll(process.getErrorStream()));
			final String stdout = readAll(process.getInputStream());
			final MonitoredProcessState state = process.waitfor();
			if (state.isKilled() || state.isRunning() || !mServices.getProgressMonitorService().continueProcessing()) {
				return null;
			}
			return new ExporterRun(state.getReturnCode(), stdout, stderr.join());
		} catch (final InterruptedException e) {
			Thread.currentThread().interrupt();
			return null;
		}
	}

	private static String readAll(final InputStream stream) {
		try {
			return new String(stream.readAllBytes(), StandardCharsets.UTF_8);
		} catch (final IOException e) {
			// the pipe is closed when the process is killed; the caller detects that through the process state
			return "";
		}
	}

	private Unit reportExporterErrors(final ExporterRun run, final String strataFile, final ILocation fileLocation) {
		final List<Diagnostic> diagnostics = parseDiagnostics(run.stdout());
		final int exitCode = run.exitCode();
		final List<IResult> results = new ArrayList<>();
		for (final Diagnostic diag : diagnostics) {
			final ILocation loc =
					diag.range() == null ? fileLocation : StrataSourceMap.toLocation(strataFile, diag.range());
			mLogger.error(loc + ": " + diag.kind() + ": " + diag.message());
			if (exitCode == EXIT_USER_ERROR && KIND_TYPE.equals(diag.kind())) {
				results.add(new TypeErrorResult<>(new LocatedElement(loc), Activator.PLUGIN_ID,
						mServices.getBacktranslationService(), diag.message()));
			} else if (exitCode == EXIT_USER_ERROR) {
				results.add(new SyntaxErrorResult(Activator.PLUGIN_ID, loc, diag.message()));
			} else if (exitCode == EXIT_UNSUPPORTED || KIND_UNSUPPORTED.equals(diag.kind())) {
				results.add(new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, loc, diag.message()));
			} else {
				final String where = diag.range() == null ? "" : " (at " + loc + ")";
				results.add(exporterFailure(exitCode, diag.kind() + ": " + diag.message() + where, run.stderr()));
			}
		}
		if (results.isEmpty()) {
			final String text = (run.stdout() + System.lineSeparator() + run.stderr()).strip();
			mLogger.error("Strata to Boogie exporter failed with exit code " + exitCode + ": " + text);
			if (exitCode == EXIT_USER_ERROR) {
				results.add(new SyntaxErrorResult(Activator.PLUGIN_ID, fileLocation, text));
			} else if (exitCode == EXIT_UNSUPPORTED) {
				results.add(new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, fileLocation, text));
			} else {
				results.add(exporterFailure(exitCode, run.stdout().strip(), run.stderr()));
			}
		}
		for (final IResult result : results) {
			mServices.getResultService().reportResult(Activator.PLUGIN_ID, result);
		}
		mServices.getProgressMonitorService().cancelToolchain();
		return emptyUnit(fileLocation);
	}

	/**
	 * An internal error of the exporter (any exit code but 0, 1 and 4).
	 */
	private static IResult exporterFailure(final int exitCode, final String message, final String stderr) {
		final StringBuilder sb = new StringBuilder();
		sb.append("The Strata to Boogie exporter failed with exit code ").append(exitCode).append('.');
		if (!message.isBlank()) {
			sb.append(' ').append(message);
		}
		if (!stderr.isBlank()) {
			sb.append(" Error output: ").append(stderr.strip());
		}
		return new ExceptionOrErrorResult(Activator.PLUGIN_ID, new StrataExporterException(sb.toString()));
	}

	private List<Diagnostic> parseDiagnostics(final String stdout) {
		final List<Diagnostic> rtr = new ArrayList<>();
		for (final String line : stdout.split("\\R")) {
			if (line.isBlank()) {
				continue;
			}
			try {
				final JsonObject obj = JsonParser.parseString(line).getAsJsonObject();
				final JsonElement range = obj.get("range");
				rtr.add(new Diagnostic(getString(obj, "kind"), getString(obj, "message"),
						range == null || range.isJsonNull() ? null : StrataRange.fromJson(range.getAsJsonObject())));
			} catch (final JsonParseException | IllegalStateException | UnsupportedOperationException
					| NullPointerException e) {
				mLogger.warn("Ignoring exporter output that is not a diagnostic: " + line);
			}
		}
		return rtr;
	}

	private static String getString(final JsonObject obj, final String member) {
		final JsonElement elem = obj.get(member);
		return elem == null || elem.isJsonNull() ? "" : elem.getAsString();
	}

	/**
	 * Parses the generated Boogie file with Ultimate's Boogie parser, which also attaches the {@code Check}
	 * annotations.
	 *
	 * @return the unit, or null if the parser reported a syntax error and cancelled the toolchain
	 */
	private Unit parseBoogie(final Path bplFile) throws IOException {
		final BoogieSymbolFactory symFactory = new BoogieSymbolFactory();
		try (final InputStream input = Files.newInputStream(bplFile)) {
			final Lexer lexer = new Lexer(input);
			lexer.setSymbolFactory(symFactory);
			final Parser parser = new Parser(lexer, symFactory, mServices);
			parser.setFileName(bplFile.toString());
			return (Unit) parser.parse().value;
		} catch (final IOException e) {
			throw e;
		} catch (final Exception e) {
			if (!mServices.getProgressMonitorService().continueProcessing()) {
				// the parser has reported a SyntaxErrorResult and cancelled the toolchain
				return null;
			}
			throw new IllegalStateException("Boogie parser failed on the output of the Strata exporter", e);
		}
	}

	/**
	 * Reports a failure that is not the fault of the Strata program as {@link ExceptionOrErrorResult}, and cancels the
	 * toolchain.
	 */
	private Unit fail(final StrataExporterException failure, final ILocation fileLocation) {
		mLogger.error(failure.getMessage());
		mServices.getResultService().reportResult(Activator.PLUGIN_ID,
				new ExceptionOrErrorResult(Activator.PLUGIN_ID, failure));
		mServices.getProgressMonitorService().cancelToolchain();
		return emptyUnit(fileLocation);
	}

	/**
	 * The model returned after an error. The toolchain is cancelled, so no later plugin sees it.
	 */
	private static Unit emptyUnit(final ILocation fileLocation) {
		return new Unit(fileLocation, new Declaration[0]);
	}

	/**
	 * @return the exporter executable, or null if there is none. A setting without a directory part is looked up on the
	 *         PATH.
	 */
	public static File findExporter(final String setting) {
		if (setting == null || setting.isBlank()) {
			return null;
		}
		if (setting.indexOf(File.separatorChar) >= 0) {
			final File file = new File(setting);
			return isExecutableFile(file) ? file.getAbsoluteFile() : null;
		}
		final String path = System.getenv("PATH");
		if (path == null) {
			return null;
		}
		for (final String dir : path.split(File.pathSeparator)) {
			if (dir.isEmpty()) {
				continue;
			}
			final File file = new File(dir, setting);
			if (isExecutableFile(file)) {
				return file.getAbsoluteFile();
			}
		}
		return null;
	}

	private static boolean isExecutableFile(final File file) {
		return file.isFile() && file.canExecute();
	}

	private static int countLines(final Path file) throws IOException {
		try (Stream<String> lines = Files.lines(file, StandardCharsets.UTF_8)) {
			return (int) lines.count();
		}
	}

	private void deleteRecursively(final Path dir) {
		try (Stream<Path> paths = Files.walk(dir)) {
			paths.sorted(Comparator.reverseOrder()).forEach(p -> p.toFile().delete());
		} catch (final IOException e) {
			mLogger.warn("Could not delete temporary directory " + dir + ": " + e.getMessage());
		}
	}

	private record ExporterRun(int exitCode, String stdout, String stderr) {
	}

	private record Diagnostic(String kind, String message, StrataRange range) {
	}

	/**
	 * An element that only carries a location, for results that need an element.
	 */
	private static final class LocatedElement extends BasePayloadContainer {

		private static final long serialVersionUID = 1L;

		LocatedElement(final ILocation location) {
			location.annotate(this);
		}
	}
}
