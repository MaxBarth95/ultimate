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

import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import com.google.gson.JsonArray;
import com.google.gson.JsonElement;
import com.google.gson.JsonObject;

import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Check;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.CheckMessageProvider;
import de.uni_freiburg.informatik.ultimate.core.lib.models.annotation.Overapprox;
import de.uni_freiburg.informatik.ultimate.core.model.models.ILocation;
import de.uni_freiburg.informatik.ultimate.core.model.models.annotation.Spec;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.BasicIcfg;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.CfgSmtToolkit;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.ConcurrencyInformation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.DefaultIcfgSymbolTable;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.ModifiableGlobalsTable;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.SmtFunctionsAndAxioms;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgEdgeFactory;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgInternalTransition;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.IcfgLocation;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.structure.debugidentifiers.StringDebugIdentifier;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormulaBuilder;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.TransFormulaUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.transitions.UnmodifiableTransFormula;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ILocalProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramNonOldVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.IProgramVar;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramConst;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramFunction;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.cfg.variables.ProgramVarUtils;
import de.uni_freiburg.informatik.ultimate.lib.modelcheckerutils.smt.predicates.TermVarsFuns;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.ManagedScript;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.SmtUtils;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.Substitution;
import de.uni_freiburg.informatik.ultimate.lib.smtlibutils.normalforms.UnfTransformer;
import de.uni_freiburg.informatik.ultimate.logic.AnnotatedTerm;
import de.uni_freiburg.informatik.ultimate.logic.ApplicationTerm;
import de.uni_freiburg.informatik.ultimate.logic.ConstantTerm;
import de.uni_freiburg.informatik.ultimate.logic.DataType;
import de.uni_freiburg.informatik.ultimate.logic.FormulaUnLet;
import de.uni_freiburg.informatik.ultimate.logic.PrintTerm;
import de.uni_freiburg.informatik.ultimate.logic.QuantifiedFormula;
import de.uni_freiburg.informatik.ultimate.logic.Rational;
import de.uni_freiburg.informatik.ultimate.logic.SMTLIBException;
import de.uni_freiburg.informatik.ultimate.logic.Script;
import de.uni_freiburg.informatik.ultimate.logic.Sort;
import de.uni_freiburg.informatik.ultimate.logic.Term;
import de.uni_freiburg.informatik.ultimate.logic.TermTransformer;
import de.uni_freiburg.informatik.ultimate.logic.TermVariable;
import de.uni_freiburg.informatik.ultimate.smtsolver.external.TermParseUtils;
import de.uni_freiburg.informatik.ultimate.source.stratacfg.CfgSmtException.Kind;
import de.uni_freiburg.informatik.ultimate.util.datastructures.SerialProvider;
import de.uni_freiburg.informatik.ultimate.util.datastructures.relation.HashRelation;

/**
 * Reads a file in the {@code cfg-smt} format (version 1 or 2, written by Strata's {@code coreToCfg}) into a
 * {@link BasicIcfg}.
 *
 * Each graph becomes a procedure without parameters whose local variables are the graph's variables. Its initial
 * location is an initial location and the entry of the procedure; the procedure gets an exit location, as procedures in
 * an ICFG have one, reached only by an infeasible edge. Graphs are independent: there are no calls. Each error location
 * gets a {@link Check} and becomes an error location of its procedure. Locations that are not reachable from the
 * initial location (in the graph, ignoring formulas) are left out, as an ICFG must not contain them; unreachable error
 * locations are returned separately so that the caller can report them as safe.
 *
 * A cover location (version 2) becomes an error location too, with a {@link Check} of {@link Spec#COVER}: Ultimate
 * reports a reached cover location as covered instead of as a violation. An unreachable cover location is returned with
 * the unreachable error locations, and is not covered.
 *
 * Every location and edge gets an {@link ILocation}: the range of the edge or of the error, or else the file only. An
 * edge with {@code abstraction} gets an {@link Overapprox}, so that a counterexample through it is reported as
 * "unable to prove" instead of as a violation.
 *
 * The bit-vector overflow predicates of SMT-LIB 2.7 are replaced by equivalent formulas, and the conversions between
 * bit-vectors and integers are renamed to {@code bv2nat} and {@code nat2bv} ({@link Smt27Rewriter}).
 *
 * The {@code declarations} are replayed in the script: declared sorts, functions and constants, and defined functions
 * and sorts. A function without parameters becomes a {@link ProgramConst} of the symbol table, any other a
 * {@link ProgramFunction}. The axioms that all graphs share are the axioms of the ICFG ({@link SmtFunctionsAndAxioms}),
 * and are asserted in the script; the other axioms of a graph are assumed on an edge from a new entry location to its
 * initial location. Axioms are closed formulas, so this is the same as assuming them in every state of the graph.
 *
 * Datatypes are declared in the script too; their constructors and selectors are functions of the theory.
 *
 * What the reader does not support it rejects with {@link Kind#UNSUPPORTED}, naming it, and it never ignores anything:
 * recursive definitions, sort definitions with parameters, sorts other than {@code Bool}, {@code Int},
 * {@code Real}, bit-vectors, floating-point numbers, arrays and uninterpreted sorts (such as strings, sequences and
 * regular languages), symbols that Ultimate's term parser does not know, other versions of the format, kinds of
 * properties and fields it does not know. Malformed JSON or SMT-LIB text is rejected with {@link Kind#SYNTAX}.
 */
public final class CfgSmtReader {

	public static final String FORMAT = "cfg-smt";
	/** The versions of the format that the reader reads; version 2 adds cover locations. */
	public static final Set<Integer> VERSIONS = Set.of(1, 2);

	/**
	 * The sorts of theories whose values Ultimate handles; an array sort is supported if its arguments are.
	 * Uninterpreted sorts are supported too.
	 */
	private static final Set<String> SUPPORTED_SORTS =
			Set.of("Bool", "Int", "Real", "BitVec", "FloatingPoint", "RoundingMode", "Array");
	/** The kinds of properties of error locations. */
	private static final Set<String> KINDS = Set.of("assert", "requires", "ensures", "invariant", "measure", "lemma");
	/** The fields of the objects of the format; a field that is not known could change the meaning. */
	private static final Set<String> FILE_FIELDS = Set.of("format", "version", "source", "declarations", "graphs");
	private static final Set<String> GRAPH_FIELDS =
			Set.of("name", "variables", "axioms", "initial", "locations", "edges");
	private static final Set<String> VARIABLE_FIELDS = Set.of("name", "sort");
	private static final Set<String> LOCATION_FIELDS = Set.of("id", "loopHead", "error");
	/** The fields of a location in version 2, which adds cover locations. */
	private static final Set<String> LOCATION_FIELDS_2 = Set.of("id", "loopHead", "error", "cover");
	private static final Set<String> ERROR_FIELDS = Set.of("label", "kind", "range");
	private static final Set<String> COVER_FIELDS = Set.of("label", "range");
	private static final Set<String> EDGE_FIELDS =
			Set.of("from", "to", "assume", "assign", "havoc", "range", "abstraction");
	private static final Set<String> ASSIGN_FIELDS = Set.of("variable", "term");
	/** How many characters of a term or declaration a message quotes. */
	private static final int QUOTE_LENGTH = 100;

	/** The quantified variable that carries a parsed term of any sort, see {@link #parseTerm}. */
	private static final String RESULT_VARIABLE = ".cfg.result";

	private final ManagedScript mMgdScript;
	private final Script mScript;
	private String mFileName;
	/** The version of the file. */
	private int mVersion;

	/**
	 * The ICFG and the error and cover locations that are left out of it because they are not reachable; their
	 * {@link Check} tells them apart.
	 */
	public record Result(BasicIcfg<IcfgLocation> icfg, List<IcfgLocation> unreachableErrorLocations) {
	}

	/** A variable of a graph: its name as written in the file and its program variable. */
	private record Variable(String name, IProgramVar programVar) {
	}

	/**
	 * A variable that may occur free in a term to be parsed: its name as written in the file, its sort, and the term
	 * that replaces it (the term variable of a program variable, or a parameter of a defined function).
	 */
	private record Bound(String name, Sort sort, Term replacement) {
	}

	private CfgSmtReader(final ManagedScript mgdScript, final String fileName) {
		mMgdScript = mgdScript;
		mScript = mgdScript.getScript();
		mFileName = fileName;
	}

	/**
	 * @param mgdScript
	 *            the script in which terms and variables are constructed; its logic must allow all theories the file
	 *            uses (ALL does)
	 * @param root
	 *            the JSON object of the file
	 * @param fileName
	 *            the name of the file, used in locations until the file's {@code source} is known
	 */
	public static Result read(final ManagedScript mgdScript, final JsonObject root, final String fileName)
			throws CfgSmtException {
		return new CfgSmtReader(mgdScript, fileName).build(root);
	}

	private Result build(final JsonObject root) throws CfgSmtException {
		final ILocation fileLoc = fileLocation();
		final String format = string(root, "format", "the file");
		if (!FORMAT.equals(format)) {
			throw new CfgSmtException(Kind.SYNTAX, fileLoc, "Not a " + FORMAT + " file: format is " + format);
		}
		final JsonElement version = root.get("version");
		if (version == null || !version.isJsonPrimitive() || !version.getAsJsonPrimitive().isNumber()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLoc, "The file has no version number");
		}
		if (VERSIONS.stream().noneMatch(v -> String.valueOf(v).equals(version.getAsString()))) {
			throw new CfgSmtException(Kind.UNSUPPORTED, fileLoc, "Version " + version.getAsString() + " of " + FORMAT
					+ " is not supported, only versions " + VERSIONS.stream().sorted().toList());
		}
		mVersion = version.getAsInt();
		mFileName = string(root, "source", "the file");
		knownFields(root, FILE_FIELDS, "the file");
		final JsonArray declarations = array(root, "declarations", "the file");
		final List<JsonObject> graphs = objects(array(root, "graphs", "the file"), "graphs");

		// first the declarations and the variables of all graphs, as transition formulas need the complete symbol
		// table
		final DefaultIcfgSymbolTable symbols = new DefaultIcfgSymbolTable();
		final Set<String> procedures = new LinkedHashSet<>();
		final Map<String, List<Variable>> variables = new HashMap<>();
		final Map<String, List<Term>> axioms = new HashMap<>();
		final Set<String> termVariableNames = new HashSet<>();
		mMgdScript.lock(this);
		try {
			for (final JsonElement declaration : declarations) {
				declare(declaration, symbols);
			}
			for (final JsonObject graph : graphs) {
				final String name = string(graph, "name", "a graph");
				if (!procedures.add(name)) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Two graphs are named " + name);
				}
				knownFields(graph, GRAPH_FIELDS, "graph " + name);
				final List<Term> graphAxioms = new ArrayList<>();
				for (final JsonElement axiom : array(graph, "axioms", "graph " + name)) {
					if (!axiom.isJsonPrimitive() || !axiom.getAsJsonPrimitive().isString()) {
						throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "An axiom of graph " + name + " is no string");
					}
					graphAxioms.add(parseTerm(axiom.getAsString(), List.of(), mScript.sort("Bool"), fileLocation()));
				}
				axioms.put(name, graphAxioms);
				final List<Variable> vars = new ArrayList<>();
				final Set<String> varNames = new HashSet<>();
				for (final JsonObject var : objects(array(graph, "variables", "graph " + name), "variables")) {
					final String varName = string(var, "name", "a variable of graph " + name);
					knownFields(var, VARIABLE_FIELDS, "variable " + varName + " of graph " + name);
					if (!varNames.add(varName)) {
						throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
								"Graph " + name + " has two variables named " + varName);
					}
					final Sort sort = parseSort(string(var, "sort", "variable " + varName),
							"variable " + varName + " of graph " + name);
					final String identifier = unquote(varName);
					final String termVariableName = ProgramVarUtils.buildBoogieVarName(identifier, name, false, false);
					if (!termVariableNames.add(termVariableName)) {
						throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(), "Variable " + varName + " of graph "
								+ name + " has the same internal name as another variable: " + termVariableName);
					}
					final ILocalProgramVar pv;
					try {
						pv = ProgramVarUtils.constructLocalProgramVar(identifier, name, sort, mMgdScript, this);
					} catch (final SMTLIBException e) {
						// its constants clash with a declared symbol
						throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(), "Variable " + varName + " of graph "
								+ name + " cannot be declared: " + e.getMessage(), e);
					}
					symbols.add(pv);
					vars.add(new Variable(varName, pv));
				}
				variables.put(name, vars);
			}
		} finally {
			mMgdScript.unlock(this);
		}
		symbols.finishConstruction();

		// the axioms of all graphs are the axioms of the ICFG; the other axioms of a graph are assumed at its start
		final List<Term> shared = new ArrayList<>(graphs.isEmpty() ? List.of() : axioms.get(procedures.iterator().next()));
		for (final List<Term> graphAxioms : axioms.values()) {
			shared.retainAll(new HashSet<>(graphAxioms));
		}
		final SmtFunctionsAndAxioms smtFunctionsAndAxioms;
		if (shared.isEmpty()) {
			smtFunctionsAndAxioms = new SmtFunctionsAndAxioms(mMgdScript);
		} else {
			mMgdScript.lock(this);
			try {
				final TermVarsFuns tvf =
						TermVarsFuns.computeTermVarsFuns(SmtUtils.and(mScript, shared), mMgdScript, symbols);
				for (final Term axiom : shared) {
					mMgdScript.assertTerm(this, axiom);
				}
				smtFunctionsAndAxioms = new SmtFunctionsAndAxioms(tvf.getClosedFormula(), tvf.getFuns(), mMgdScript);
			} finally {
				mMgdScript.unlock(this);
			}
		}

		final Map<String, List<ILocalProgramVar>> noParams = new HashMap<>();
		for (final String proc : procedures) {
			noParams.put(proc, Collections.emptyList());
		}
		final IcfgEdgeFactory edgeFactory = new IcfgEdgeFactory(new SerialProvider());
		final CfgSmtToolkit toolkit = new CfgSmtToolkit(
				new ModifiableGlobalsTable(new HashRelation<String, IProgramNonOldVar>()), mMgdScript, symbols,
				procedures, noParams, noParams, edgeFactory,
				new ConcurrencyInformation(Collections.emptyMap(), Collections.emptyMap(), Collections.emptySet()),
				smtFunctionsAndAxioms);
		final BasicIcfg<IcfgLocation> icfg = new BasicIcfg<>(mFileName, toolkit, IcfgLocation.class);
		fileLocation().annotate(icfg);

		final List<IcfgLocation> unreachableErrors = new ArrayList<>();
		for (final JsonObject graph : graphs) {
			final String name = string(graph, "name", "a graph");
			final List<Term> ownAxioms = new ArrayList<>(axioms.get(name));
			ownAxioms.removeAll(shared);
			buildGraph(graph, name, variables.get(name), ownAxioms, icfg, symbols, edgeFactory, unreachableErrors);
		}
		return new Result(icfg, unreachableErrors);
	}

	private void buildGraph(final JsonObject graph, final String proc, final List<Variable> vars,
			final List<Term> ownAxioms, final BasicIcfg<IcfgLocation> icfg, final DefaultIcfgSymbolTable symbols,
			final IcfgEdgeFactory edgeFactory, final List<IcfgLocation> unreachableErrors) throws CfgSmtException {
		final String where = "graph " + proc;
		final Map<String, JsonObject> locations = new LinkedHashMap<>();
		for (final JsonObject loc : objects(array(graph, "locations", where), "locations")) {
			final String id = string(loc, "id", "a location of " + where);
			if (locations.put(id, loc) != null) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), where + " has two locations " + id);
			}
			knownFields(loc, mVersion >= 2 ? LOCATION_FIELDS_2 : LOCATION_FIELDS, "location " + id + " of " + where);
			if (loc.has("error")) {
				knownFields(object(loc, "error", id), ERROR_FIELDS, "the error of location " + id + " of " + where);
			}
			if (loc.has("cover")) {
				knownFields(object(loc, "cover", id), COVER_FIELDS, "the cover of location " + id + " of " + where);
				if (loc.has("error")) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
							"location " + id + " of " + where + " is both an error and a cover location");
				}
			}
			final JsonElement hint = loc.get("loopHead");
			if (hint != null && !(hint.isJsonPrimitive() && hint.getAsJsonPrimitive().isBoolean())) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
						"loopHead of location " + id + " of " + where + " is no boolean");
			}
		}
		final String initial = string(graph, "initial", where);
		if (!locations.containsKey(initial)) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), where + ": unknown initial location " + initial);
		}
		final List<JsonObject> edges = objects(array(graph, "edges", where), "edges");
		final Map<String, List<String>> successors = new HashMap<>();
		for (final JsonObject edge : edges) {
			final String from = string(edge, "from", "an edge of " + where);
			final String to = string(edge, "to", "an edge of " + where);
			final ILocation edgeLoc = range(edge);
			knownFields(edge, EDGE_FIELDS, "an edge of " + where + " from " + from + " to " + to);
			if (edge.has("assign")) {
				knownFields(object(edge, "assign", where), ASSIGN_FIELDS, "an assignment of " + where);
			}
			for (final String end : List.of(from, to)) {
				if (!locations.containsKey(end)) {
					throw new CfgSmtException(Kind.SYNTAX, edgeLoc,
							where + ": edge to or from unknown location " + end);
				}
			}
			if (locations.get(from).has("error")) {
				throw new CfgSmtException(Kind.SYNTAX, edgeLoc, where + ": edge leaves error location " + from);
			}
			if (locations.get(from).has("cover")) {
				throw new CfgSmtException(Kind.SYNTAX, edgeLoc, where + ": edge leaves cover location " + from);
			}
			successors.computeIfAbsent(from, x -> new ArrayList<>()).add(to);
		}
		final Set<String> loopHeads = new HashSet<>();
		final Set<String> reachable = explore(initial, successors, loopHeads);
		for (final Map.Entry<String, JsonObject> entry : locations.entrySet()) {
			final JsonElement hint = entry.getValue().get("loopHead");
			if (hint != null && hint.getAsBoolean()) {
				loopHeads.add(entry.getKey());
			}
		}

		final Map<String, IcfgLocation> icfgLocations = new HashMap<>();
		for (final Map.Entry<String, JsonObject> entry : locations.entrySet()) {
			final String id = entry.getKey();
			final JsonObject error = entry.getValue().has("error") ? object(entry.getValue(), "error", id)
					: entry.getValue().has("cover") ? object(entry.getValue(), "cover", id) : null;
			final IcfgLocation loc = new IcfgLocation(new StringDebugIdentifier(id), proc);
			if (error == null) {
				fileLocation().annotate(loc);
			} else {
				range(error).annotate(loc);
				(entry.getValue().has("cover") ? coverCheck(error, where) : check(error, where)).annotate(loc);
			}
			if (!reachable.contains(id)) {
				if (error != null) {
					unreachableErrors.add(loc);
				}
				continue;
			}
			icfgLocations.put(id, loc);
			final boolean isEntry = id.equals(initial) && ownAxioms.isEmpty();
			icfg.addLocation(loc, isEntry, error != null, isEntry, false, loopHeads.contains(id), false);
		}
		final IcfgLocation entry;
		if (ownAxioms.isEmpty()) {
			entry = icfgLocations.get(initial);
		} else {
			// the axioms of this graph only, assumed on an edge from a new entry to the initial location; they are
			// closed formulas, so assuming them once is assuming them everywhere
			entry = new IcfgLocation(new StringDebugIdentifier(freshId("$axioms", locations)), proc);
			fileLocation().annotate(entry);
			icfg.addLocation(entry, true, false, true, false, false, false);
			final UnmodifiableTransFormula tf;
			mMgdScript.lock(this);
			try {
				tf = TransFormulaBuilder.constructTransFormulaFromTerm(SmtUtils.and(mScript, ownAxioms), Set.of(),
						symbols.getConstants(), mMgdScript);
			} finally {
				mMgdScript.unlock(this);
			}
			final IcfgLocation target = icfgLocations.get(initial);
			final IcfgInternalTransition assumeAxioms = edgeFactory.createInternalTransition(entry, target, null, tf);
			entry.addOutgoing(assumeAxioms);
			target.addIncoming(assumeAxioms);
			fileLocation().annotate(assumeAxioms);
		}
		// procedures of an ICFG have an exit location; this one is reached only by an infeasible edge, which keeps it
		// in copies of the ICFG that contain only what is reachable (as block encoding makes)
		final IcfgLocation exit = new IcfgLocation(new StringDebugIdentifier(freshId("$exit", locations)), proc);
		fileLocation().annotate(exit);
		icfg.addLocation(exit, false, false, false, true, false, false);
		final IcfgInternalTransition toExit = edgeFactory.createInternalTransition(entry, exit, null,
				TransFormulaBuilder.constructTransFormulaFromTerm(mScript.term("false"), Set.of(), mMgdScript));
		entry.addOutgoing(toExit);
		exit.addIncoming(toExit);
		fileLocation().annotate(toExit);

		final Map<String, IProgramVar> byName = new HashMap<>();
		final List<Bound> bound = new ArrayList<>();
		for (final Variable var : vars) {
			byName.put(var.name(), var.programVar());
			bound.add(new Bound(var.name(), var.programVar().getSort(), var.programVar().getTermVariable()));
		}
		for (final JsonObject edge : edges) {
			final String from = string(edge, "from", where);
			if (!reachable.contains(from)) {
				continue;
			}
			final ILocation edgeLoc = range(edge);
			final UnmodifiableTransFormula tf = transFormula(edge, bound, byName, symbols, edgeLoc, where);
			final IcfgLocation source = icfgLocations.get(from);
			final IcfgLocation target = icfgLocations.get(string(edge, "to", where));
			final IcfgInternalTransition transition = edgeFactory.createInternalTransition(source, target, null, tf);
			source.addOutgoing(transition);
			target.addIncoming(transition);
			edgeLoc.annotate(transition);
			if (edge.has("abstraction")) {
				new Overapprox(string(edge, "abstraction", "an edge of " + where), edgeLoc).annotate(transition);
			}
		}
	}

	/** An id that is not among the ids of {@code locations}: {@code base}, perhaps with a number appended. */
	private static String freshId(final String base, final Map<String, JsonObject> locations) {
		String id = base;
		for (int i = 1; locations.containsKey(id); i++) {
			id = base + i;
		}
		return id;
	}

	private UnmodifiableTransFormula transFormula(final JsonObject edge, final List<Bound> vars,
			final Map<String, IProgramVar> byName, final DefaultIcfgSymbolTable symbols, final ILocation edgeLoc,
			final String where) throws CfgSmtException {
		final int operations =
				(edge.has("assume") ? 1 : 0) + (edge.has("assign") ? 1 : 0) + (edge.has("havoc") ? 1 : 0);
		if (operations != 1) {
			throw new CfgSmtException(Kind.SYNTAX, edgeLoc,
					where + ": an edge needs exactly one of assume, assign and havoc");
		}
		if (edge.has("assume")) {
			final Term formula = parseTerm(string(edge, "assume", where), vars, mScript.sort("Bool"), edgeLoc);
			final Set<IProgramVar> used = new LinkedHashSet<>();
			for (final TermVariable tv : formula.getFreeVars()) {
				used.add(symbols.getProgramVar(tv));
			}
			return TransFormulaBuilder.constructTransFormulaFromTerm(formula, used, symbols.getConstants(),
					mMgdScript);
		}
		if (edge.has("assign")) {
			final JsonObject assign = object(edge, "assign", where);
			final IProgramVar lhs = variable(byName, string(assign, "variable", where), edgeLoc, where);
			final Term rhs = parseTerm(string(assign, "term", where), vars, lhs.getSort(), edgeLoc);
			return TransFormulaBuilder.constructAssignment(List.of(lhs), List.of(rhs), symbols, mMgdScript);
		}
		final Set<IProgramVar> havocked = new LinkedHashSet<>();
		for (final JsonElement name : array(edge, "havoc", where)) {
			if (!name.isJsonPrimitive() || !name.getAsJsonPrimitive().isString()) {
				throw new CfgSmtException(Kind.SYNTAX, edgeLoc, where + ": havoc needs a list of variable names");
			}
			havocked.add(variable(byName, name.getAsString(), edgeLoc, where));
		}
		return TransFormulaUtils.constructHavoc(havocked, mMgdScript);
	}

	private static IProgramVar variable(final Map<String, IProgramVar> byName, final String name,
			final ILocation edgeLoc, final String where) throws CfgSmtException {
		final IProgramVar pv = byName.get(name);
		if (pv == null) {
			throw new CfgSmtException(Kind.SYNTAX, edgeLoc, where + ": unknown variable " + name);
		}
		return pv;
	}

	/**
	 * The locations reachable from {@code initial}; adds the targets of back edges of a depth-first search to
	 * {@code loopHeads}.
	 */
	private static Set<String> explore(final String initial, final Map<String, List<String>> successors,
			final Set<String> loopHeads) {
		final Set<String> visited = new HashSet<>();
		final Set<String> onStack = new HashSet<>();
		// iterative DFS: a frame is a location and the index of its next successor
		final Deque<Object[]> stack = new ArrayDeque<>();
		visited.add(initial);
		onStack.add(initial);
		stack.push(new Object[] { initial, 0 });
		while (!stack.isEmpty()) {
			final Object[] frame = stack.peek();
			final String loc = (String) frame[0];
			final List<String> succs = successors.getOrDefault(loc, List.of());
			final int next = (Integer) frame[1];
			if (next == succs.size()) {
				stack.pop();
				onStack.remove(loc);
				continue;
			}
			frame[1] = next + 1;
			final String succ = succs.get(next);
			if (onStack.contains(succ)) {
				loopHeads.add(succ);
			} else if (visited.add(succ)) {
				onStack.add(succ);
				stack.push(new Object[] { succ, 0 });
			}
		}
		return visited;
	}

	/**
	 * The check of a cover location; its message names the label.
	 */
	private Check coverCheck(final JsonObject cover, final String where) throws CfgSmtException {
		final String label = string(cover, "label", "a cover location of " + where);
		final CheckMessageProvider messages = new CheckMessageProvider();
		final String property = String.format(" (cover [%s])", label);
		messages.registerPositiveMessageOverride(Spec.COVER, () -> Spec.COVER.getDefaultPositiveMessage() + property);
		messages.registerNegativeMessageOverride(Spec.COVER, () -> Spec.COVER.getDefaultNegativeMessage() + property);
		return new Check(Spec.COVER, messages);
	}

	/**
	 * The check of an error location; its message names the kind and the label of the property.
	 */
	private Check check(final JsonObject error, final String where) throws CfgSmtException {
		final String kind = string(error, "kind", "an error location of " + where);
		final String label = string(error, "label", "an error location of " + where);
		if (!KINDS.contains(kind)) {
			throw new CfgSmtException(Kind.UNSUPPORTED, range(error),
					"The kind " + kind + " of property " + label + " of " + where + " is not supported");
		}
		final Spec spec = switch (kind) {
		case "requires" -> Spec.PRE_CONDITION;
		case "ensures" -> Spec.POST_CONDITION;
		case "invariant" -> Spec.INVARIANT;
		// assert, measure and lemma
		default -> Spec.ASSERT;
		};
		final CheckMessageProvider messages = new CheckMessageProvider();
		final String property = String.format(" (%s [%s])", kind, label);
		messages.registerPositiveMessageOverride(spec, () -> spec.getDefaultPositiveMessage() + property);
		messages.registerNegativeMessageOverride(spec, () -> spec.getDefaultNegativeMessage() + property);
		return new Check(spec, messages);
	}

	/**
	 * Parses a term over the variables {@code vars} (of a graph, or the parameters of a defined function). The term is
	 * wrapped as {@code (forall ((r S) vars) (= r term))}, so that it may be of any sort and the variables are bound;
	 * the bound variables are then replaced.
	 */
	private Term parseTerm(final String text, final List<Bound> vars, final Sort sort, final ILocation loc)
			throws CfgSmtException {
		final String literal = stringLiteral(text);
		if (literal != null) {
			// the parser may fail on string literals before their sort is checked
			throw new CfgSmtException(Kind.UNSUPPORTED, loc,
					"Not supported: the string literal " + quote(literal) + " in the term " + quote(text));
		}
		final String rewritten;
		try {
			rewritten = Smt27Rewriter.rewrite(text);
		} catch (final IllegalArgumentException e) {
			throw new CfgSmtException(Kind.SYNTAX, loc, "Malformed term " + text + ": " + e.getMessage(), e);
		}
		final StringBuilder sb = new StringBuilder("(forall ((");
		sb.append(PrintTerm.quoteIdentifier(RESULT_VARIABLE)).append(' ').append(sort).append(')');
		for (final Bound var : vars) {
			sb.append(" (").append(PrintTerm.quoteIdentifier(unquote(var.name()))).append(' ').append(var.sort())
					.append(')');
		}
		sb.append(") (= ").append(PrintTerm.quoteIdentifier(RESULT_VARIABLE)).append(' ').append(rewritten)
				.append("))");
		final Term parsed;
		try {
			parsed = TermParseUtils.parseTerm(mScript, sb.toString());
		} catch (final SMTLIBException | UnsupportedOperationException | ClassCastException e) {
			if (isUnknownSymbol(e)) {
				throw new CfgSmtException(Kind.UNSUPPORTED, loc,
						"Not supported: " + e.getMessage() + " in the term " + quote(text), e);
			}
			throw new CfgSmtException(Kind.SYNTAX, loc,
					"Cannot parse the term " + text + " as a term of sort " + sort + ": " + e.getMessage(), e);
		}
		if (!(parsed instanceof QuantifiedFormula)) {
			throw new CfgSmtException(Kind.SYNTAX, loc, "Cannot parse the term " + text);
		}
		final QuantifiedFormula quantified = (QuantifiedFormula) parsed;
		final TermVariable[] bound = quantified.getVariables();
		final Term equality = new FormulaUnLet().unlet(quantified.getSubformula());
		if (bound.length != vars.size() + 1 || !(equality instanceof ApplicationTerm)
				|| ((ApplicationTerm) equality).getParameters().length != 2) {
			throw new CfgSmtException(Kind.SYNTAX, loc, "Cannot parse the term " + text);
		}
		final Term term = ((ApplicationTerm) equality).getParameters()[1];
		if (!term.getSort().equals(sort)) {
			throw new CfgSmtException(Kind.SYNTAX, loc,
					"The term " + text + " has sort " + term.getSort() + ", expected " + sort);
		}
		final String unsupported = unsupported(term);
		if (unsupported != null) {
			throw new CfgSmtException(Kind.UNSUPPORTED, loc,
					"Not supported: " + unsupported + " in the term " + quote(text));
		}
		final Map<Term, Term> substitution = new HashMap<>();
		for (int i = 0; i < vars.size(); i++) {
			substitution.put(bound[i + 1], vars.get(i).replacement());
		}
		// Ultimate expects terms in its normal form, e.g. without (+ x 0) or distinct
		final Term pairwise = new PairwiseDistinct(mScript).transform(term);
		return new UnfTransformer(mScript).transform(Substitution.apply(mMgdScript, substitution, pairwise));
	}

	/** Writes {@code distinct} with more than two arguments as a conjunction of disequalities of two terms. */
	private static final class PairwiseDistinct extends TermTransformer {
		private final Script mScript;

		private PairwiseDistinct(final Script script) {
			mScript = script;
		}

		@Override
		public void convertApplicationTerm(final ApplicationTerm appTerm, final Term[] newArgs) {
			if (!"distinct".equals(appTerm.getFunction().getName()) || newArgs.length <= 2) {
				super.convertApplicationTerm(appTerm, newArgs);
				return;
			}
			final List<Term> conjuncts = new ArrayList<>();
			for (int i = 0; i < newArgs.length; i++) {
				for (int j = i + 1; j < newArgs.length; j++) {
					conjuncts.add(mScript.term("distinct", newArgs[i], newArgs[j]));
				}
			}
			setResult(mScript.term("and", conjuncts.toArray(Term[]::new)));
		}
	}

	/** @return the first string literal in the SMT-LIB text {@code text}, or null if it has none */
	private static String stringLiteral(final String text) {
		int i = 0;
		while (i < text.length()) {
			final char c = text.charAt(i);
			if (c == '|') {
				final int end = text.indexOf('|', i + 1);
				if (end < 0) {
					return null;
				}
				i = end + 1;
			} else if (c == ';') {
				final int end = text.indexOf('\n', i);
				if (end < 0) {
					return null;
				}
				i = end + 1;
			} else if (c == '"') {
				int end = i + 1;
				while (end < text.length() && (text.charAt(end) != '"'
						|| end + 1 < text.length() && text.charAt(end + 1) == '"')) {
					end += text.charAt(end) == '"' ? 2 : 1;
				}
				return text.substring(i, Math.min(end + 1, text.length()));
			} else {
				i++;
			}
		}
		return null;
	}

	/** Whether the parser failed because it does not know a function symbol or sort. */
	private static boolean isUnknownSymbol(final Exception e) {
		final String message = String.valueOf(e.getMessage());
		return message.contains("Undeclared function symbol") || message.contains("Unknown function symbol")
				|| message.contains("Undeclared sort") || message.contains("not declared");
	}

	/**
	 * @return a description of the first subterm of {@code term} that Ultimate does not support (a subterm or bound
	 *         variable of a sort that is not supported, a constant that is no number or bit-vector, a lambda or match
	 *         term), or null if there is none
	 */
	private static String unsupported(final Term term) {
		final Deque<Term> todo = new ArrayDeque<>();
		final Set<Term> seen = new HashSet<>();
		todo.push(term);
		while (!todo.isEmpty()) {
			final Term t = todo.pop();
			if (!seen.add(t)) {
				continue;
			}
			final String sort = unsupported(t.getSort());
			if (sort != null) {
				return "the sort " + sort + " (of " + quote(t.toString()) + ")";
			}
			if (t instanceof ConstantTerm) {
				final Object value = ((ConstantTerm) t).getValue();
				if (!(value instanceof BigInteger) && !(value instanceof Rational)) {
					return "the constant " + quote(t.toString());
				}
			} else if (t instanceof ApplicationTerm) {
				for (final Term param : ((ApplicationTerm) t).getParameters()) {
					todo.push(param);
				}
			} else if (t instanceof QuantifiedFormula) {
				for (final TermVariable var : ((QuantifiedFormula) t).getVariables()) {
					todo.push(var);
				}
				todo.push(((QuantifiedFormula) t).getSubformula());
			} else if (t instanceof AnnotatedTerm) {
				todo.push(((AnnotatedTerm) t).getSubterm());
			} else if (!(t instanceof TermVariable)) {
				return "the term " + quote(t.toString());
			}
		}
		return null;
	}

	/**
	 * @return the sort or argument of {@code sort} that is not supported, or null if Ultimate supports the sort: a sort
	 *         of {@link #SUPPORTED_SORTS} or an uninterpreted sort, with supported arguments
	 */
	private static String unsupported(final Sort sort) {
		final Sort real = sort.getRealSort();
		if (real.isInternal() && !SUPPORTED_SORTS.contains(real.getName())) {
			return real.toString();
		}
		for (final Sort argument : real.getArguments()) {
			final String unsupported = unsupported(argument);
			if (unsupported != null) {
				return unsupported;
			}
		}
		return null;
	}

	/** Rejects a field of {@code object} that is not in {@code known}: it could change the meaning. */
	private void knownFields(final JsonObject object, final Set<String> known, final String where)
			throws CfgSmtException {
		for (final String field : object.keySet()) {
			if (!known.contains(field)) {
				throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
						"The field " + field + " of " + where + " is not supported");
			}
		}
	}

	/** At most {@link #QUOTE_LENGTH} characters of a text, for messages. */
	private static String quote(final Object text) {
		final String string = text instanceof JsonElement && ((JsonElement) text).isJsonPrimitive()
				? ((JsonElement) text).getAsString()
				: String.valueOf(text);
		return string.length() <= QUOTE_LENGTH ? string : string.substring(0, QUOTE_LENGTH) + "...";
	}

	/**
	 * A sort in SMT-LIB syntax, such as {@code Int}, {@code (_ BitVec 8)}, {@code (Array Int Bool)} or a declared sort,
	 * that Ultimate supports.
	 *
	 * @param where
	 *            what has the sort, for messages
	 */
	private Sort parseSort(final String text, final String where) throws CfgSmtException {
		final SExpr sexpr;
		try {
			sexpr = SExpr.parse(text);
		} catch (final IllegalArgumentException e) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
					"Malformed sort " + text + " of " + where + ": " + e.getMessage(), e);
		}
		return parseSort(sexpr, where);
	}

	private Sort parseSort(final SExpr text, final String where) throws CfgSmtException {
		return parseSort(text, Map.of(), where);
	}

	/**
	 * @param params
	 *            the sort parameters in scope, by name
	 */
	private Sort parseSort(final SExpr text, final Map<String, Sort> params, final String where)
			throws CfgSmtException {
		final Sort sort;
		try {
			sort = sort(text, params);
		} catch (final SMTLIBException e) {
			if (isUnknownSymbol(e)) {
				// a sort that the script does not know
				throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
						"The sort " + text + " is not supported (" + where + "): " + e.getMessage(), e);
			}
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
					"Malformed sort " + text + " of " + where + ": " + e.getMessage(), e);
		} catch (final IllegalArgumentException e) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
					"Malformed sort " + text + " of " + where + ": " + e.getMessage(), e);
		}
		final String unsupported = unsupported(sort);
		if (unsupported != null) {
			throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
					"The sort " + unsupported + " is not supported (" + where + ")");
		}
		return sort;
	}

	private Sort sort(final SExpr text, final Map<String, Sort> params) {
		if (text.isAtom()) {
			final Sort param = params.get(unquote(text.atom()));
			return param != null ? param : mScript.sort(unquote(text.atom()));
		}
		if (text.size() == 0 || !text.child(0).isAtom()) {
			throw new IllegalArgumentException("no sort");
		}
		if ("_".equals(text.child(0).atom())) {
			// an indexed sort such as (_ BitVec 8)
			if (text.size() < 3) {
				throw new IllegalArgumentException("no index");
			}
			final String[] indices = new String[text.size() - 2];
			for (int i = 2; i < text.size(); i++) {
				if (!text.child(i).isAtom()) {
					throw new IllegalArgumentException("index is no numeral");
				}
				indices[i - 2] = text.child(i).atom();
			}
			return mScript.sort(unquote(text.child(1).atom()), indices);
		}
		final Sort[] arguments = new Sort[text.size() - 1];
		for (int i = 1; i < text.size(); i++) {
			arguments[i - 1] = sort(text.child(i), params);
		}
		return mScript.sort(unquote(text.child(0).atom()), arguments);
	}

	/**
	 * Replays one command of {@code declarations} in the script, and adds the declared function to the symbol table:
	 * a constant as a {@link ProgramConst}, any other function as a {@link ProgramFunction}.
	 */
	private void declare(final JsonElement element, final DefaultIcfgSymbolTable symbols) throws CfgSmtException {
		if (!element.isJsonPrimitive() || !element.getAsJsonPrimitive().isString()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "A declaration is no string");
		}
		final String text = element.getAsString();
		final SExpr decl;
		try {
			decl = SExpr.parse(text);
		} catch (final IllegalArgumentException e) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(),
					"Malformed declaration " + quote(text) + ": " + e.getMessage(), e);
		}
		if (decl.isAtom() || decl.size() == 0 || !decl.child(0).isAtom()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
		}
		final String command = decl.child(0).atom();
		final String where = "declaration " + quote(text);
		switch (command) {
		case "declare-sort": {
			expect(decl, 3, text);
			final int arity = arity(decl.child(2), text);
			try {
				mScript.declareSort(symbol(decl.child(1), text), arity);
			} catch (final SMTLIBException e) {
				throw cannotDeclare(text, e);
			}
			return;
		}
		case "define-sort": {
			expect(decl, 4, text);
			if (decl.child(2).isAtom() || decl.child(2).size() != 0) {
				throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
						"Sort definitions with parameters are not supported: " + quote(text));
			}
			final Sort definition = parseSort(decl.child(3), where);
			try {
				mScript.defineSort(symbol(decl.child(1), text), new Sort[0], definition);
			} catch (final SMTLIBException e) {
				throw cannotDeclare(text, e);
			}
			return;
		}
		case "declare-const": {
			expect(decl, 3, text);
			declareFunction(symbol(decl.child(1), text), new Sort[0], parseSort(decl.child(2), where), null, text,
					symbols);
			return;
		}
		case "declare-fun": {
			expect(decl, 4, text);
			if (decl.child(2).isAtom()) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
			}
			final Sort[] params = new Sort[decl.child(2).size()];
			for (int i = 0; i < params.length; i++) {
				params[i] = parseSort(decl.child(2).child(i), where);
			}
			declareFunction(symbol(decl.child(1), text), params, parseSort(decl.child(3), where), null, text,
					symbols);
			return;
		}
		case "define-fun": {
			expect(decl, 5, text);
			if (decl.child(2).isAtom()) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
			}
			final List<Bound> params = new ArrayList<>();
			for (final SExpr param : decl.child(2).children()) {
				if (param.isAtom() || param.size() != 2) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
				}
				final String name = param.child(0).atom();
				if (name == null) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
				}
				final Sort sort = parseSort(param.child(1), where);
				params.add(new Bound(name, sort, mScript.variable(unquote(name), sort)));
			}
			final Sort result = parseSort(decl.child(3), where);
			final Term body = parseTerm(decl.child(4).text(), params, result, fileLocation());
			declareFunction(symbol(decl.child(1), text), params.stream().map(Bound::sort).toArray(Sort[]::new),
					result, new Definition(params.stream().map(p -> (TermVariable) p.replacement())
							.toArray(TermVariable[]::new), body),
					text, symbols);
			return;
		}
		case "declare-datatype": {
			expect(decl, 3, text);
			declareDatatypes(List.of(symbol(decl.child(1), text)), List.of(decl.child(2)), text);
			return;
		}
		case "declare-datatypes": {
			expect(decl, 3, text);
			final List<String> names = new ArrayList<>();
			final List<Integer> arities = new ArrayList<>();
			for (final SExpr sortDecl : decl.child(1).children()) {
				if (sortDecl.isAtom() || sortDecl.size() != 2) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
				}
				names.add(symbol(sortDecl.child(0), text));
				arities.add(arity(sortDecl.child(1), text));
			}
			if (decl.child(2).isAtom() || decl.child(2).size() != names.size()) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
			}
			for (int i = 0; i < names.size(); i++) {
				final int params = parameters(decl.child(2).child(i)).size();
				if (params != arities.get(i)) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text)
							+ ": " + names.get(i) + " has " + params + " parameters, not " + arities.get(i));
				}
			}
			declareDatatypes(names, decl.child(2).children(), text);
			return;
		}
		case "define-fun-rec":
		case "define-funs-rec":
			throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
					"Recursive definitions are not supported: " + quote(text));
		default:
			throw new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
					"The command " + command + " is not supported as a declaration: " + quote(text));
		}
	}

	/**
	 * Declares datatypes in the script; their constructors and selectors are functions of the theory, not of the
	 * program.
	 *
	 * @param declarations
	 *            for each datatype, its constructors, or {@code (par (params) constructors)}
	 */
	private void declareDatatypes(final List<String> names, final List<SExpr> declarations, final String text)
			throws CfgSmtException {
		final String where = "declaration " + quote(text);
		final DataType[] datatypes = new DataType[names.size()];
		try {
			for (int i = 0; i < names.size(); i++) {
				datatypes[i] = mScript.datatype(names.get(i), parameters(declarations.get(i)).size());
			}
		} catch (final SMTLIBException e) {
			throw cannotDeclare(text, e);
		}
		final DataType.Constructor[][] constructors = new DataType.Constructor[names.size()][];
		final Sort[][] sortParams = new Sort[names.size()][];
		for (int i = 0; i < names.size(); i++) {
			final List<String> paramNames = parameters(declarations.get(i));
			final Map<String, Sort> params = new HashMap<>();
			if (!paramNames.isEmpty()) {
				sortParams[i] = mScript.sortVariables(paramNames.toArray(String[]::new));
				for (int j = 0; j < paramNames.size(); j++) {
					params.put(paramNames.get(j), sortParams[i][j]);
				}
			}
			final SExpr constrs = paramNames.isEmpty() ? declarations.get(i) : declarations.get(i).child(2);
			if (constrs.isAtom() || constrs.size() == 0) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
			}
			constructors[i] = new DataType.Constructor[constrs.size()];
			for (int j = 0; j < constrs.size(); j++) {
				final SExpr constr = constrs.child(j);
				if (constr.isAtom() || constr.size() == 0) {
					throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
				}
				final String[] selectors = new String[constr.size() - 1];
				final Sort[] argumentSorts = new Sort[constr.size() - 1];
				for (int k = 1; k < constr.size(); k++) {
					final SExpr selector = constr.child(k);
					if (selector.isAtom() || selector.size() != 2) {
						throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
					}
					selectors[k - 1] = symbol(selector.child(0), text);
					argumentSorts[k - 1] = parseSort(selector.child(1), params, where);
				}
				try {
					constructors[i][j] = mScript.constructor(symbol(constr.child(0), text), selectors, argumentSorts);
				} catch (final SMTLIBException e) {
					throw cannotDeclare(text, e);
				}
			}
		}
		try {
			mScript.declareDatatypes(datatypes, constructors, sortParams);
		} catch (final SMTLIBException e) {
			throw cannotDeclare(text, e);
		}
	}

	/** The names of the sort parameters of a datatype declaration {@code (par (params) constructors)}, else none. */
	private static List<String> parameters(final SExpr declaration) {
		if (declaration.isAtom() || declaration.size() != 3 || !"par".equals(declaration.child(0).atom())
				|| declaration.child(1).isAtom()) {
			return List.of();
		}
		final List<String> result = new ArrayList<>();
		for (final SExpr param : declaration.child(1).children()) {
			result.add(unquote(String.valueOf(param.atom())));
		}
		return result;
	}

	/** The parameters and the body of a defined function. */
	private record Definition(TermVariable[] params, Term body) {
	}

	private void declareFunction(final String name, final Sort[] params, final Sort result,
			final Definition definition, final String text, final DefaultIcfgSymbolTable symbols)
			throws CfgSmtException {
		try {
			if (definition == null) {
				mScript.declareFun(name, params, result);
			} else {
				mScript.defineFun(name, definition.params(), result, definition.body());
			}
		} catch (final SMTLIBException e) {
			throw cannotDeclare(text, e);
		}
		if (params.length == 0) {
			// a constant; transition formulas may contain the constants of the program
			final ProgramConst constant = new ProgramConst(name, (ApplicationTerm) mScript.term(name), false);
			symbols.add(constant);
		} else {
			symbols.addFun(new ProgramFunction(mScript.getFunctionSymbol(name)));
		}
	}

	private CfgSmtException cannotDeclare(final String text, final SMTLIBException e) {
		return new CfgSmtException(Kind.UNSUPPORTED, fileLocation(),
				"Cannot declare " + quote(text) + ": " + e.getMessage(), e);
	}

	private void expect(final SExpr decl, final int size, final String text) throws CfgSmtException {
		if (decl.size() != size) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
		}
	}

	private String symbol(final SExpr symbol, final String text) throws CfgSmtException {
		if (!symbol.isAtom()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text));
		}
		return unquote(symbol.atom());
	}

	private int arity(final SExpr numeral, final String text) throws CfgSmtException {
		try {
			return Integer.parseInt(numeral.atom());
		} catch (final NumberFormatException e) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "Malformed declaration " + quote(text), e);
		}
	}

	/** The symbol without the bars of a quoted symbol. */
	private static String unquote(final String symbol) {
		if (symbol.length() >= 2 && symbol.startsWith("|") && symbol.endsWith("|")) {
			return symbol.substring(1, symbol.length() - 1);
		}
		return symbol;
	}

	private ILocation fileLocation() {
		return new CfgSmtLocation(mFileName);
	}

	/** The location of the {@code range} of an edge or error, or the file only if it has none. */
	private ILocation range(final JsonObject owner) throws CfgSmtException {
		if (!owner.has("range")) {
			return fileLocation();
		}
		final JsonObject range = object(owner, "range", "a range");
		return new CfgSmtLocation(mFileName, integer(range, "startLine"), integer(range, "endLine"),
				integer(range, "startColumn"), integer(range, "endColumn"));
	}

	private int integer(final JsonObject range, final String field) throws CfgSmtException {
		final JsonElement value = range.get(field);
		if (value == null || !value.isJsonPrimitive() || !value.getAsJsonPrimitive().isNumber()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "A range has no number " + field);
		}
		return value.getAsInt();
	}

	private String string(final JsonObject owner, final String field, final String where) throws CfgSmtException {
		final JsonElement value = owner.get(field);
		if (value == null || !value.isJsonPrimitive() || !value.getAsJsonPrimitive().isString()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), where + " has no string " + field);
		}
		return value.getAsString();
	}

	private JsonArray array(final JsonObject owner, final String field, final String where) throws CfgSmtException {
		final JsonElement value = owner.get(field);
		if (value == null || !value.isJsonArray()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), where + " has no list " + field);
		}
		return value.getAsJsonArray();
	}

	private JsonObject object(final JsonObject owner, final String field, final String where) throws CfgSmtException {
		final JsonElement value = owner.get(field);
		if (value == null || !value.isJsonObject()) {
			throw new CfgSmtException(Kind.SYNTAX, fileLocation(), where + " has no object " + field);
		}
		return value.getAsJsonObject();
	}

	private List<JsonObject> objects(final JsonArray array, final String field) throws CfgSmtException {
		final List<JsonObject> result = new ArrayList<>();
		for (final JsonElement element : array) {
			if (!element.isJsonObject()) {
				throw new CfgSmtException(Kind.SYNTAX, fileLocation(), "An element of " + field + " is no object");
			}
			result.add(element.getAsJsonObject());
		}
		return result;
	}
}
