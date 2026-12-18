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
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.regex.Pattern;

import com.google.gson.Gson;
import com.google.gson.JsonObject;
import com.google.gson.JsonParseException;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.DefaultLocation;
import de.uni_freiburg.informatik.ultimate.core.lib.results.PositiveResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.SyntaxErrorResult;
import de.uni_freiburg.informatik.ultimate.core.lib.results.UnsupportedSyntaxResult;
import de.uni_freiburg.informatik.ultimate.core.lib.translation.DefaultTranslator;
import de.uni_freiburg.informatik.ultimate.core.model.ISource;
import de.uni_freiburg.informatik.ultimate.core.model.models.IElement;
import de.uni_freiburg.informatik.ultimate.core.model.models.ModelType;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.core.model.preferences.IPreferenceProvider;
import de.uni_freiburg.informatik.ultimate.core.model.results.IResult;
import de.uni_freiburg.informatik.ultimate.core.model.services.ILogger;
import de.uni_freiburg.informatik.ultimate.core.model.services.IUltimateServiceProvider;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdge;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.SolverMode;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.solverbuilder.SolverBuilder.SolverSettings;
import de.uni_freiburg.informatik.ultimate.logic.Logics;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.plugins.generator.icfgbuilder.preferences.IcfgPreferenceInitializer;
import de.uni_freiburg.informatik.ultimate.source.stratacfg.CfgSmtException.Kind;

/**
 * Reads control-flow graphs in the {@code cfg-smt} format, which Strata writes for Strata Core programs
 * ({@code strata coreToCfg}), into an ICFG. The toolchain {@code AutomizerStrata.xml} runs TraceAbstraction on it.
 *
 * A file is recognized by its start, <code>{"format": "cfg-smt"</code> (with any whitespace), not by its name.
 *
 * The SMT script is built like the IcfgBuilder's, from the IcfgBuilder's solver settings, but always with logic ALL.
 */
public class StrataCfgSource implements ISource {

	private static final String FILE_TYPE = ".cfg.json";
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
		return Arrays.stream(files).filter(StrataCfgSource::isCfgSmt).toArray(File[]::new);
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
		final JsonObject root;
		try {
			root = new Gson().fromJson(Files.readString(file.toPath(), StandardCharsets.UTF_8), JsonObject.class);
		} catch (final JsonParseException e) {
			return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, fileLocation(file),
					"The file is not valid JSON: " + e.getMessage()));
		}
		final CfgSmtReader.Result result;
		try {
			result = CfgSmtReader.read(new ManagedScript(mServices, constructScript(file.getName())), root,
					file.getName());
		} catch (final CfgSmtException e) {
			if (e.getKind() == Kind.UNSUPPORTED) {
				return abort(new UnsupportedSyntaxResult<>(Activator.PLUGIN_ID, e.getLocation(), e.getMessage()));
			}
			return abort(new SyntaxErrorResult(Activator.PLUGIN_ID, e.getLocation(), e.getMessage()));
		}
		// results stay on the level of the ICFG: the edges carry the source ranges
		mServices.getBacktranslationService()
				.addTranslator(new DefaultTranslator<>(IcfgEdge.class, IcfgEdge.class, Term.class, Term.class));
		for (final IcfgLocation error : result.unreachableErrorLocations()) {
			mLogger.info("Error location %s of %s is not reachable in the graph", error, error.getProcedure());
			mServices.getResultService().reportResult(Activator.PLUGIN_ID,
					new PositiveResult<>(Activator.PLUGIN_NAME, error, mServices.getBacktranslationService()));
		}
		mLogger.info("Read %d graphs from %s", result.icfg().getProcedureEntryNodes().size(), file.getName());
		return result.icfg();
	}

	private IElement abort(final IResult result) {
		mLogger.error(result.getShortDescription() + ": " + result.getLongDescription());
		mServices.getResultService().reportResult(Activator.PLUGIN_ID, result);
		mServices.getProgressMonitorService().cancelToolchain();
		return null;
	}

	private static DefaultLocation fileLocation(final File file) {
		return new DefaultLocation(file.getName(), -1, -1, -1, -1);
	}

	/**
	 * The script of the IcfgBuilder ({@code CfgBuilder.constructAndInitializeSolver}), from the same settings, with
	 * logic ALL: formulas of the file may use every theory.
	 */
	private Script constructScript(final String filename) {
		final IPreferenceProvider prefs = mServices.getPreferenceProvider(
				de.uni_freiburg.informatik.ultimate.plugins.generator.icfgbuilder.Activator.PLUGIN_ID);
		final SolverMode solverMode = prefs.getEnum(IcfgPreferenceInitializer.LABEL_SOLVER, SolverMode.class);
		final boolean fakeNonIncrementalScript =
				prefs.getBoolean(IcfgPreferenceInitializer.LABEL_FAKE_NON_INCREMENTAL_SCRIPT);
		final boolean dumpSmtScriptToFile = prefs.getBoolean(IcfgPreferenceInitializer.LABEL_DUMP_TO_FILE);
		final boolean compressSmtScript = prefs.getBoolean(IcfgPreferenceInitializer.LABEL_COMPRESS_SMT_DUMP_FILE);
		final String pathOfDumpedScript = prefs.getString(IcfgPreferenceInitializer.LABEL_DUMP_PATH);
		final String commandExternalSolver = prefs.getString(IcfgPreferenceInitializer.LABEL_EXT_SOLVER_COMMAND);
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
		return new String[] { FILE_TYPE };
	}

	@Override
	public ModelType getOutputDefinition() {
		return new ModelType(Activator.PLUGIN_ID, ModelType.Type.CFG, mFileNames);
	}

	@Override
	public IPreferenceInitializer getPreferences() {
		return null;
	}

	@Override
	public void finish() {
		// nothing to do
	}
}
