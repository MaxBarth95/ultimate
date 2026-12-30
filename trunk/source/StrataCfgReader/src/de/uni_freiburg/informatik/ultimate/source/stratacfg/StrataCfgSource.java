/*
 * Copyright (C) 2026 University of Freiburg
 *
 * This file is part of the ULTIMATE StrataCfgReader plug-in.
 *
 * The ULTIMATE StrataCfgReader plug-in is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published
 * by the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * The ULTIMATE StrataCfgReader plug-in is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with the ULTIMATE StrataCfgReader plug-in. If not, see <http://www.gnu.org/licenses/>.
 *
 * Additional permission under GNU GPL version 3 section 7:
 * If you modify the ULTIMATE StrataCfgReader plug-in, or any covered work, by linking
 * or combining it with Eclipse RCP (or a modified version of Eclipse RCP),
 * containing parts covered by the terms of the Eclipse Public License, the
 * licensors of the ULTIMATE StrataCfgReader plug-in grant you additional permission
 * to convey the resulting work.
 */
package de.uni_freiburg.informatik.ultimate.source.stratacfg;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.regex.Pattern;

import com.google.gson.Gson;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.lib.results.CoverResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.ExceptionOrErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.PositiveResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.SyntaxErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.UnsupportedSyntaxResult;
import de.uni_freiburg.informatik.ultimate.core.lib.util.MonitoredProcess;
import de.uni_freiburg.informatik.ultimate.core.lib.util.MonitoredProcess.MonitoredProcessState;
import de.uni_freiburg.informatik.ultimate.core.model.ISource;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelType;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.SolverMode;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.SolverSettings;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.plugins.generator.icfgbuilder.preferences.IcfgPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.source.stratacfg.CfgSmtException.Kind;

/**
 * Reads control-flow graphs in the {@code cfg-smt} format, which Strata writes for Strata Core programs
 * ({@code strata coreToCfg}), into an ICFG. The toolchain {@code AutomizerStrata.xml} runs block encoding and
 * TraceAbstraction on it, with the settings {@code strata-Reach-Automizer_Default.epf}.
 *
 * A {@code cfg-smt} file is recognized by its start, <code>{"format": "cfg-smt"</code> (with any whitespace), not by
 * its name. A Strata Core program, a file whose name ends with {@code .core.st}, is first translated by the Strata
 * executable of the setting {@link StrataCfgPreferenceInitializer#LABEL_STRATA_EXECUTABLE}, as
 * {@code <executable> coreToCfg <file> --output <temporary file>}; locations then refer to the {@code .core.st} file.
 *
 * A {@code .conf} file of the Certora Prover, which names a Solidity contract and its specification in CVL, is translated
 * by the script of the setting {@link StrataCfgPreferenceInitializer#LABEL_CVL_EXPORTER}, as
 * {@code <script> <file> --output <temporary file>}; locations then refer to the specification.
 *
 * The SMT script is built like the IcfgBuilder's, from the IcfgBuilder's solver settings, but always with logic ALL.
 */
public class StrataCfgSource implements ISource {

	private static final String FILE_TYPE = ".cfg.json";
	private static final String CORE_FILE_TYPE = ".core.st";
	private static final String CVL_FILE_TYPE = ".conf";
	/** Exit codes of {@code coreToCfg} and of the CVL exporter. */
	private static final int EXIT_SYNTAX_ERROR = 1;
	private static final int EXIT_UNSUPPORTED = 4;
	private static final Pattern HEADER =
			Pattern.compile("^\\uFEFF?\\{\\s*\"format\"\\s*:\\s*\"" + CfgSmtReader.FORMAT + "\"");
	/** How many bytes of a file are read to recognize it. */
	private static final int HEADER_BYTES = 256;

	private IUltimateServiceProvider mServices;
	private ILogger mLogger;
	private List<String> mFileNames = Collections.emptyList();

	@Override
	public void init() {
		// nothing to do
	}

	@Override
	public String getPluginName() {
		return Activator.PLUGIN_NAME;
	}

	@Override
	public String getPluginID() {
		return Activator.PLUGIN_ID;
	}

	@Override
	public void setServices(final IUltimateServiceProvider services) {
		mServices = services;
		mLogger = services.getLoggingService().getLogger(Activator.PLUGIN_ID);
	}

	@Override
	public File[] parseable(final File[] files) {
		return Arrays.stream(files).filter(f -> isCfgSmt(f) || isCore(f) || isCvl(f)).toArray(File[]::new);
	}

	private static boolean isCore(final File file) {
		return file.isFile() && file.getName().endsWith(CORE_FILE_TYPE);
	}

	private static boolean isCvl(final File file) {
		return file.isFile() && file.getName().endsWith(CVL_FILE_TYPE);
	}

	private static boolean isCfgSmt(final File file) {
		if (!file.isFile()) {
			return false;
		}
		try (InputStream in = Files.newInputStream(file.toPath())) {
			final String start = new String(in.readNBytes(HEADER_BYTES), StandardCharsets.UTF_8);
			return HEADER.matcher(start).find();
		} catch (final IOException e) {
			return false;
		}
	}

	@Override
	public IElement parseAST(final File[] files) throws Exception {
		if (files.length != 1) {
			throw new IllegalArgumentException("Expected exactly one cfg-smt file, got " + files.length + " files");
		}
		final File file = files[0];
		mFileNames = List.of(file.getAbsolutePath());
		if (isCore(file)) {
			return parseCore(file);
		}
		if (isCvl(file)) {
			return parseCvl(file);
		}
		return parseCfgSmt(file, file);
	}

	/**
	 * Reads a {@code cfg-smt} file.
	 *
	 * @param file
	 *            the {@code cfg-smt} file
	 * @param input
	 *            the file the user gave, for locations of errors
	 */
	private IElement parseCfgSmt(final File file, final File input) throws IOException {
		final JsonObject root;
		try {
			root = new Gson().fromJson(Files.readString(file.toPath(), StandardCharsets.UTF_8), JsonObject.class);
		} catch (final JsonParseException e) {
			return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, fileLocation(input),
					"The file is not valid JSON: " + e.getMessage()));
		}
		if (root == null) {
			return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, fileLocation(input), "The file is empty"));
		}
		final ManagedScript script = new ManagedScript(mServices, constructScript(input.getName(), root));
		final CfgSmtReader.Result result;
		try {
			result = CfgSmtReader.read(script, root, input.getName());
		} catch (final CfgSmtException e) {
			if (e.getKind() == Kind.UNSUPPORTED) {
				return abort(new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, e.getLocation(), e.getMessage()));
			}
			return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, e.getLocation(), e.getMessage()));
		} catch (final RuntimeException | AssertionError | StackOverflowError e) {
			// the file is well-formed as far as the reader checks, but Ultimate fails to build its ICFG: an error of
			// Ultimate, not a construct that the reader does not support
			mLogger.error("Exception while reading " + input.getName(), e);
			return abort(new ExceptionOrErrorResult(Activator.PLUGIN_ID, e));
		}
		// results stay on the level of the ICFG; traces are printed with the source ranges of the edges
		mServices.getBacktranslationService().addTranslator(new StrataCfgTranslator());
		for (final IcfgLocation error : result.unreachableErrorLocations()) {
			final Check check = Check.getAnnotation(error);
			if (check != null && check.getSpec().contains(Spec.COVER)) {
				// no run reaches it, so it is not covered
				mLogger.info("Cover location %s of %s is not reachable in the graph", error, error.getProcedure());
				mServices.getResultService().reportResult(Activator.PLUGIN_ID,
						new CoverResult<>(Activator.PLUGIN_NAME, error, false));
				continue;
			}
			mLogger.info("Error location %s of %s is not reachable in the graph", error, error.getProcedure());
			mServices.getResultService().reportResult(Activator.PLUGIN_ID,
					new PositiveResult<>(Activator.PLUGIN_NAME, error, mServices.getBacktranslationService()));
		}
		mLogger.info("Read %d graphs from %s", result.icfg().getProcedureEntryNodes().size(), input.getName());
		return result.icfg();
	}

	/**
	 * Translates a Strata Core program with {@code coreToCfg} of the Strata executable into a temporary
	 * {@code cfg-smt} file, and reads that. The program is given by its absolute path, which the exporter writes into
	 * the file as the {@code source} of all locations.
	 */
	private IElement parseCore(final File file) throws IOException, InterruptedException {
		return parseExported(file, "a Strata Core program (" + CORE_FILE_TYPE + ")", "the Strata executable",
				StrataCfgPreferenceInitializer.LABEL_STRATA_EXECUTABLE, "--stratacfg.path.to.strata.executable",
				"coreToCfg");
	}

	/**
	 * Translates a Solidity contract and its specification in CVL, given by a {@code .conf} file of the Certora Prover,
	 * with the CVL exporter, and reads the result: one graph for each rule.
	 */
	private IElement parseCvl(final File file) throws IOException, InterruptedException {
		return parseExported(file, "a file of the Certora Prover (" + CVL_FILE_TYPE + ")", "the CVL exporter",
				StrataCfgPreferenceInitializer.LABEL_CVL_EXPORTER, "--stratacfg.path.to.cvl.exporter");
	}

	/**
	 * Runs {@code <exporter> <arguments> <file> --output <temporary file>} and reads the temporary {@code cfg-smt} file.
	 *
	 * @param label
	 *            the setting that has the exporter; {@code option} is its name on the command line
	 */
	private IElement parseExported(final File file, final String fileDescription, final String exporter,
			final String label, final String option, final String... arguments)
			throws IOException, InterruptedException {
		final String executable = mServices.getPreferenceProvider(Activator.PLUGIN_ID).getString(label).trim();
		if (executable.isEmpty()) {
			return abort(new ExceptionOrErrorResult(Activator.PLUGIN_ID,
					new ExporterException("Reading " + fileDescription + " needs " + exporter + ": set the setting \""
							+ label + "\" of " + Activator.PLUGIN_NAME + " (on the command line: " + option + ")")));
		}
		final Path cfgFile = Files.createTempFile("strata", FILE_TYPE);
		try {
			final List<String> commandLine = new ArrayList<>(List.of(executable));
			commandLine.addAll(List.of(arguments));
			commandLine.addAll(List.of(file.getAbsolutePath(), "--output", cfgFile.toAbsolutePath().toString()));
			final String[] command = commandLine.toArray(String[]::new);
			final int exitCode;
			final String output;
			final MonitoredProcess started;
			try {
				started = MonitoredProcess.exec(command, null, null, mServices);
			} catch (final IOException e) {
				return abort(new ExceptionOrErrorResult(Activator.PLUGIN_ID,
						new ExporterException("Cannot run " + exporter + " (setting \"" + label + "\"): "
								+ e.getMessage())));
			}
			try (MonitoredProcess process = started) {
				// read both streams while the process runs, so that it does not block on full pipes
				final CompletableFuture<String> stdout = readAsync(process.getInputStream());
				final CompletableFuture<String> stderr = readAsync(process.getErrorStream());
				// kills the exporter at the timeout; a grace period of 0 would wait until it ends
				final MonitoredProcessState state = process.impatientWaitUntilTimeout(1);
				if (!mServices.getProgressMonitorService().continueProcessing()) {
					// timeout or cancellation, which Ultimate reports itself
					return null;
				}
				output = (stderr.join() + System.lineSeparator() + stdout.join()).strip();
				if (state.isRunning() || state.isKilled()) {
					return abort(new ExceptionOrErrorResult(Activator.PLUGIN_ID,
							new ExporterException(String.join(" ", command) + " did not finish. " + output)));
				}
				exitCode = state.getReturnCode();
			}
			mLogger.info("%s: exit code %d", String.join(" ", command), exitCode);
			if (exitCode == 0 && !output.isEmpty()) {
				mLogger.info(output);
			}
			switch (exitCode) {
			case 0:
				return parseCfgSmt(cfgFile.toFile(), file);
			case EXIT_SYNTAX_ERROR:
				return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, fileLocation(file), output));
			case EXIT_UNSUPPORTED:
				return abort(new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, fileLocation(file), output));
			default:
				return abort(new ExceptionOrErrorResult(Activator.PLUGIN_ID, new ExporterException(
						String.join(" ", command) + " failed with exit code " + exitCode + ". " + output)));
			}
		} finally {
			Files.deleteIfExists(cfgFile);
		}
	}

	private static CompletableFuture<String> readAsync(final InputStream stream) {
		return CompletableFuture.supplyAsync(() -> {
			try {
				return new String(stream.readAllBytes(), StandardCharsets.UTF_8);
			} catch (final IOException e) {
				return "";
			}
		});
	}

	private IElement abort(final IResult result) {
		mLogger.error(result.getShortDescription() + ": " + result.getLongDescription());
		mServices.getResultService().reportResult(Activator.PLUGIN_ID, result);
		mServices.getProgressMonitorService().cancelToolchain();
		return null;
	}

	/**
	 * The command of {@link IcfgPreferenceInitializer#LABEL_EXT_SOLVER_COMMAND_REGEX} if the file uses regular
	 * expressions but does not mention the sort RegLan (cvc5 rejects free symbols of that sort), that command is not
	 * empty and the solver is external (as {@code CfgBuilder} does for Boogie). Otherwise the command of
	 * {@link StrataCfgPreferenceInitializer#LABEL_EXT_SOLVER_COMMAND_QUANTIFIERS} if the file has quantifiers and that
	 * command is not empty, and else the command of {@link IcfgPreferenceInitializer#LABEL_EXT_SOLVER_COMMAND}.
	 */
	private String chooseExternalSolverCommand(final IPreferenceProvider prefs, final SolverMode solverMode,
			final JsonObject root) {
		final String command = prefs.getString(IcfgPreferenceInitializer.LABEL_EXT_SOLVER_COMMAND);
		if (solverMode == SolverMode.Internal_SMTInterpol) {
			return command;
		}
		return chooseExternalSolverCommand(CfgSmtRegexUsage.of(root), command,
				prefs.getString(IcfgPreferenceInitializer.LABEL_EXT_SOLVER_COMMAND_REGEX),
				mServices.getPreferenceProvider(Activator.PLUGIN_ID)
						.getString(StrataCfgPreferenceInitializer.LABEL_EXT_SOLVER_COMMAND_QUANTIFIERS),
				mLogger);
	}

	static String chooseExternalSolverCommand(final CfgSmtRegexUsage usage, final String command,
			final String commandForRegex, final String commandForQuantifiers, final ILogger logger) {
		if (!commandForRegex.isEmpty() && usage.usesRegularExpressions()) {
			if (!usage.mentionsRegLan()) {
				logger.info("The file uses regular expressions, the solver of the ICFG is: " + commandForRegex);
				return commandForRegex;
			}
			logger.info("The file uses regular expressions, but mentions the sort RegLan (a symbol of that sort, which "
					+ "cvc5 rejects when free), so it does not get the solver for regular expressions");
		}
		if (!commandForQuantifiers.isEmpty() && usage.usesQuantifiers()) {
			logger.info("The file has quantifiers, the solver of the ICFG is: " + commandForQuantifiers);
			return commandForQuantifiers;
		}
		return command;
	}

	private static ILocation fileLocation(final File file) {
		return new CfgSmtLocation(file.getName());
	}

	/**
	 * The script of the IcfgBuilder ({@code CfgBuilder.constructAndInitializeSolver}), from the same settings, with
	 * logic ALL: formulas of the file may use every theory. As there, a file with regular expressions gets the command
	 * of {@link IcfgPreferenceInitializer#LABEL_EXT_SOLVER_COMMAND_REGEX} unless it has symbols of sort RegLan.
	 */
	private Script constructScript(final String filename, final JsonObject root) {
		final IPreferenceProvider prefs = mServices.getPreferenceProvider(
				de.uni_freiburg.informatik.ultimate.plugins.generator.icfgbuilder.Activator.PLUGIN_ID);
		final SolverMode solverMode = prefs.getEnum(IcfgPreferenceInitializer.LABEL_SOLVER, SolverMode.class);
		final boolean fakeNonIncrementalScript =
				prefs.getBoolean(IcfgPreferenceInitializer.LABEL_FAKE_NON_INCREMENTAL_SCRIPT);
		final boolean dumpSmtScriptToFile = prefs.getBoolean(IcfgPreferenceInitializer.LABEL_DUMP_TO_FILE);
		final boolean compressSmtScript = prefs.getBoolean(IcfgPreferenceInitializer.LABEL_COMPRESS_SMT_DUMP_FILE);
		final String pathOfDumpedScript = prefs.getString(IcfgPreferenceInitializer.LABEL_DUMP_PATH);
		final String commandExternalSolver = chooseExternalSolverCommand(prefs, solverMode, root);
		final boolean dumpUnsatCoreTrackBenchmark =
				prefs.getBoolean(IcfgPreferenceInitializer.LABEL_DUMP_UNSAT_CORE_BENCHMARK);
		final boolean dumpMainTrackBenchmark =
				prefs.getBoolean(IcfgPreferenceInitializer.LABEL_DUMP_MAIN_TRACK_BENCHMARK);
		final Map<String, String> additionalSmtOptions =
				prefs.getKeyValueMap(IcfgPreferenceInitializer.LABEL_ADDITIONAL_SMT_OPTIONS);
		final SolverSettings solverSettings =
				SolverBuilder.constructSolverSettings().setUseFakeIncrementalScript(fakeNonIncrementalScript)
						.setDumpSmtScriptToFile(dumpSmtScriptToFile, pathOfDumpedScript, filename, compressSmtScript)
						.setDumpUnsatCoreTrackBenchmark(dumpUnsatCoreTrackBenchmark)
						.setDumpMainTrackBenchmark(dumpMainTrackBenchmark)
						.setUseExternalSolver(true, commandExternalSolver, Logics.ALL).setSolverMode(solverMode)
						.setAdditionalOptions(additionalSmtOptions);
		return SolverBuilder.buildAndInitializeSolver(mServices, solverSettings, "StrataCfgReaderScript");
	}

	@Override
	public String[] getFileTypes() {
		return new String[] { FILE_TYPE, CORE_FILE_TYPE, CVL_FILE_TYPE };
	}

	@Override
	public ModelType getOutputDefinition() {
		return new ModelType(Activator.PLUGIN_ID, ModelType.Type.CFG, mFileNames);
	}

	@Override
	public IPreferenceInitializer getPreferences() {
		return new StrataCfgPreferenceInitializer();
	}

	@Override
	public void finish() {
		// nothing to do
	}

	/**
	 * A failure of the Strata executable or the CVL exporter. It has no stack trace: its message says all.
	 */
	private static final class ExporterException extends Exception {
		private static final long serialVersionUID = 1L;

		private ExporterException(final String message) {
			super(message, null, false, false);
		}
	}
}
