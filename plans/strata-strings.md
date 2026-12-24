# Plan: SMT strings and regular expressions in Ultimate

## Context

Ultimate rejects or mishandles the SMT-LIB theory of strings (`String`, `RegLan`, string literals, `str.*`, `re.*`).
Strata's CFG route needs it: 171 of the 2,599 cfg-smt exports use strings or regular expressions (census after cover
support: 157 rejected for strings, 14 for regex). The goal is broad support along a whole trace-abstraction run, with
no wrong verdict. Where support is partial, Ultimate rejects the input up front with a named reason, or reports
unknown.

Two branches (user's decision: generic work on upstream `dev`):
- **`strata-strings`** (worktree `ultimate-strata-strings`): reset to `upstream/dev`. It holds the generic support:
  SMT library, solver bridge, term utilities, Boogie back-translation, the new refinement strategy SPIDER and the
  guard. Tested by JUnit, SMT scripts and Boogie programs over the builtin `String` sort. Boogie has no string literals
  yet, so literals are tested by JUnit and SMT scripts only.
- **`strata-cfg-reader-strings`** (later, new worktree): from `strata-cfg-reader`, merging `strata-strings`. It holds
  the reader changes and the Strata comparison. Held until the writer fixes the cpString gap (user's decision).

Rules: one step per commit; verify, report, wait for the go-ahead. Push only on the user's word, to origin.

Coordination:
- `strata-cfg-strings` was told that this session owns strings. It has not answered (it is waiting on its own user);
  its findings will be merged in when they arrive.
- The writer bug went to `strata-core-cfg-export` (see "Probe results").

## How the points were found

- Reading the code, plus three read-only surveys (SMT library, solver bridge, trace checks and solver choice).
- Probes on a scratch copy of the `strata-limitations` deployment in the job's tmp dir. Nothing in the worktree, the
  other deployments or `~/.m2` was touched.
  - The probe reader lifts the three string rejections.
  - Runs: 12 programs, then all 171, with and without `-ea`; plus Boogie programs over the builtin `String` sort.
- Bundled solvers: z3 4.15.4, cvc5 1.4.2, MathSAT 5.6.17, Bitwuzla 0.9.1. Escape semantics checked on z3 and cvc5.
- References: `strata verify` (strataLaurel, Strata-fork) on all 171 programs; `check_cfg.py` (Strata-fork, bounded
  z3).

What the probes showed:
1. With the reader opened, every string trace check crashed:
   - `AssertionError: unexpected ConstantTerm` in `NonDeclaringTermTransferrer`;
   - or `SMTLIBException: Undeclared type: String`, because WOLF sent the trace to MathSAT.
2. With those two patched: verdicts. Every `*_t` check of the CBMC string tests is proved and every `*_f` check
   violated, as named. Over 171 programs Ultimate causes no wrong verdict; the export causes 5 wrong checks (writer
   gap).
3. `-ea`: `AssertionError` in `QuotedObject.<init>` for every `\u{..}` literal; another in `UltimateNormalFormUtils`
   (`UnmodifiableTransFormula:84`).
4. Counterexamples silently leave out string variables (`VAL [main_x=1]` without `main_s`).
5. z3, which has no time limit in WOLF, diverges on strings with quantified axioms. Four runs never finished. On one
   query, cvc5 says unknown at once.
6. Boogie with `type {:builtin "String"} string;` and builtin `str.*` functions runs end to end (with the same two
   patches). A string literal in Boogie is a syntax error.

## Every point that changes

**Today** = what happens now; **change**; **test**. Line numbers are from `strata-cfg-reader`; they are located again
on `dev`.

### A. Library-SMTLIB (vendored SMTInterpol logic)

1. `logic/QuotedObject` has no `equals`/`hashCode`.
   - **Today:** silent. `Theory.constant` interns by `value.equals`, so equal literals are different terms. As a
     result:
     - `binaryEquality`'s `lhs == rhs` misses them;
     - term-keyed maps and caches (predicate unifier, substitutions, transfer) see two terms;
     - `CommuhashUtils` orders by identity hash, so the normal form changes from run to run.
   - **Change:** `equals`/`hashCode` on the value and the 2.5 flag.
2. `logic/Theory.string(QuotedObject)` keeps the raw text.
   - **Today:** silent. `"A"` and `"\u{41}"` are different terms. A raw non-ASCII character would be sent raw: z3
     reads it as UTF-8 bytes (`str.len "é"` = 2), and cvc5 rejects it.
   - **Change:** new class `logic/StringLiterals`:
     - decode by the SMT-LIB 2.6 strings theory: `\ud₃d₂d₁d₀` and `\u{d…}` with 1–5 hex digits up to `2FFFF`;
       anything else is literal text;
     - encode canonically: printable ASCII except `\` is kept, everything else is `\u{h}` in lowercase;
     - reject a raw character outside ASCII (above 0x7F), with a named reason. A raw ASCII control character
       (e.g. a tab, or the DEL that z3 prints) stands for itself: that reading is unambiguous, and the canonical form
       never sends it raw.
   - **Hook (user's decision):** SMTInterpol's `Theory` builds the canonical `QuotedObject(…, true)`. The hook sits in
     `Theory.constant` for a `QuotedObject` of the string sort, which `Theory.string` calls, so that every way of
     building a string constant gets it. Printing (`quoteString25`, doubling `"`) is then right for z3 and cvc5.
   - **Test for 1 and 2:** JUnit `StringLiteralsTest` (Library-SMTLIBTest):
     - `\u{d83d}\u{de00}` (length 2) is not `\u{1f600}` (length 1);
     - `\u{5c}u{d800}` has length 8; `\u{10FFFF}` is 10 literal characters; `\u{2ffff}` is an escape and
       `\u{30000}` is not; `\u0041` = `A`;
     - `"A"` and `"\u{41}"` give the same `Term`; printing and parsing round-trip, including `""`.
     - A script runs the 127 distinct corpus literals plus this table through bundled z3 and cvc5 (`str.len`,
       `str.to_code` per character) and checks they agree with the decoder.
     - The existing Library-SMTLIBTest and SMTInterpolTest suites still pass.

### B. SMTSolverBridge (solver answers and `TermParseUtils`)

3. `scriptResult.flex`, state `STRING`, uses SMT-LIB 2.0 escapes.
   - **Today:** `"a""b"` becomes two tokens; `"a\"` runs past its end, which blocks a live solver stream; `"\\"`
     loses a character.
   - **Change:** 2.6 rules: `[^"]+`, `""` → `"`, and `"` ends the string. `\u` is decoded by item 2. Raw `\` and DEL,
     which z3 prints, are accepted.
   - **Error messages** (found in step 2): the same lexer reads `(error "…")`, and the solvers quote the message
     differently. z3 4.15 writes `"` as `\"` and `\` raw; cvc5 1.4 and MathSAT 5.6 write both raw; cvc5's messages
     can span lines. The message gets its own lexer states: a `"` ends it only where `)` and the end of the line
     follow; `\"` is a quote, other backslashes stay. A single-line message of any of the three solvers is read
     exactly, and z3 goes on after an error. A raw `")` at the end of an inner line of a multi-line cvc5 message
     still cuts it short, as before; cvc5 exits after such parse errors.
   - **Test:** JUnit:
     - `TermParseUtils` on item 2's table;
     - `Executor` get-value parsing of verbatim z3 4.15.4 and cvc5 1.4.2 answers (`"q""\u{0}\\u{c3}\u{a9}"`,
       `"\\"`, `"\u{5c}u{41}"`, raw DEL);
     - `ModelParserTest` still passes.
4. `scriptResult.cup`: the one-argument `new QuotedObject(n)` throws `AssertionError` under `-ea` for `\` or `"`.
   - **Change:** use the two-argument constructor.
   - **Test:** as 3, with `-ea`.
5. `Scriptor.getValue` and `NonIncrementalScriptor.getValue` throw `UnsupportedOperationException` for any sort but
   numeric, Bool, BitVec and FP.
   - **Change:** allow `String`. `RegLan` stays rejected, since cvc5 cannot give its value.
   - **Test:** a send test (pattern of the bridge's existing send tests): get-value of String variables from z3 and
     cvc5.

### C. Library-SmtLibUtils

6. `scripttransfer/NonDeclaringTermTransferrer.convertConstantTerm`.
   - **Today:** `AssertionError("unexpected ConstantTerm")` for string literals. That breaks every fresh trace-check
     script, axiom and definition transfer, LBE independence and Craig back-transfer.
   - **Change:** a `QuotedObject` becomes `mScript.string(value)`.
   - **Test:** JUnit transfer between two scripts.
7. `UltimateNormalFormUtils.rootRespectsUltimateNormalForm(ConstantTerm)`.
   - **Today:** `assert false` for a string literal. It is asserted in `UnmodifiableTransFormula`,
     `BasicPredicateFactory`, `DualJunctionDer`, `XnfDer`, `Elim1Store` and `DeclarableFunctionSymbol`.
   - **Change:** accept a canonical `QuotedObject` of sort `String`.
   - **Test:** JUnit; `-ea` runs.
8. `SmtUtils.isSortForWhichWeCanGetValues`.
   - **Today:** silent: string variables are missing from counterexamples. Callers: `TraceCheck`,
     `IcfgProgramExecutionBuilder`, `IncrementalHoareTripleChecker`, `DebuggingHoareTripleChecker`.
   - **Change:** include `String`. `RegLan` stays out, but `TraceCheck` logs at info level which variables it leaves
     out and why. The callers `FixpointCheck` (LassoRanker) and the Hoare triple checkers now also get string values,
     from the solver that already holds the strings.
   - **Test:** step 5.
9. `quantifier/XnfUpd.tryToEliminate`.
   - **Today:** `AssertionError("expecting sat or unsat")` when `checkSat` of a junct without non-theory symbols (a
     ground theory term) is UNKNOWN, which is likely with strings.
   - **Change:** keep the junct in the result (equivalent: it has no variable) and log it at info level. The checks
     of connected juncts already treat UNKNOWN as "not superfluous".
   - **Test:** JUnit `XnfUpdUnknownTest` (Library-ModelCheckerUtilsTest) with a wrapper around z3 that answers
     UNKNOWN for `str.in_re`: exists and forall, with and without other removable or unremovable juncts. The QE suites
     (`QuantifierEliminationTest`, `QuantifierEliminationRegressionTest`, `ArrayQuantifierEliminationTest`,
     `QuantifierEliminationDivMod`, `XnfTransformerTest`, `SimplificationTest`) give the same results as before.
10. `solverbuilder/LoggingScriptForMainTrackBenchmarks.determineLogic`.
    - **Today:** silent: string logics are skipped, so a dump with strings gets e.g. `QF_LIA`, which z3 rejects
      (`unknown sort 'String'`). `TermClassifier` records only the sort of each subterm, so strings nested in an
      array sort (`(= a b)` over `(Array Int String)`) are not even seen.
    - **Change:** new class `StringSorts` (SmtLibUtils) with the sort and term walks that `StringTheoryUsage` (item
      13) had; `StringTheoryUsage` now uses it. Hook in `postprocessCommandStack`: if an asserted term uses strings,
      the logic is `ALL`.
    - **Test:** JUnit `StringBenchmarkLogicTest`: a string variable, arrays of strings without `select`, and a regular
      expression get `ALL`, and a benchmark without strings keeps `QF_LIA`; z3 reads every written benchmark without
      error.

### D. Library-ModelCheckerUtils (Boogie back-translation, the `dev` test vehicle)

11. `boogie/Term2Expression.translate(ConstantTerm)`.
    - **Today:** `UnsupportedOperationException("unknown kind of Term")` for a `QuotedObject`. It is reached once item 8
      requests string values on the Boogie route, and by any string literal in a back-translated predicate.
    - **Change:** a `QuotedObject` becomes a `StringLiteral` of the program's builtin string type.
      `TypeSortTranslator.getType` already maps the declared builtin sort. Its text is the canonical SMT-LIB 2.6
      literal with a quote written twice, so the printed value is the SMT-LIB literal (`s="""\u{5c}\u{e9}"`).
    - **Test:** Boogie counterexamples show string values.

### E. TraceAbstraction: refinement strategy SPIDER (user's decision)

12. New strategy SPIDER:
    - **Change:**
      - a `RefinementStrategy.SPIDER` enum value with Javadoc, in `TraceAbstractionPreferenceInitializer` (CRLF);
      - new class `strategy/SpiderRefinementStrategy`: cvc5, then z3, both `FPandBPonlyIfFpWasNotPerfect`, with
        `createIpAbStrategyModuleStraightlineAll` as in WOLF. It does this for every trace, with or without strings;
      - a case in `StrategyFactory.createStrategy`. Any other exhaustive switch over `RefinementStrategy` (grep) gets
        SPIDER too.
    - **Test:** Boogie string programs under SPIDER: the log shows cvc5, and z3 only after a cvc5 unknown. Verdicts
      as expected.
13. Guard for every other strategy.
    - **Today:** WOLF on `dev` sends any quantifier-free trace to MathSAT first, so a string trace fails with
      `Undeclared type: String`. SMTInterpol (FIXED_PREFERENCES default, CAMEL, TAIPAN, …) fails with
      `Unsupported internal sort: String`. Bitwuzla also has no strings. These failures are loud but name no reason.
    - **Change:**
      - new class `tracehandling/StringTheoryUsage`. Its own walk finds `String`/`RegLan` in the sorts of all
        subterms and quantified variables of the trace's transformulas, the axioms and the definitions. It also checks
        the sorts of all symbols in the ICFG script's `HistoryRecordingScript.getSymbolTable()`, since a trace check
        declares all of them.
      - Hook at the start of `StrategyFactory.constructStrategy`: if a strategy other than SPIDER meets strings, it
        throws `UnsupportedOperationException("Refinement strategy X does not support the SMT theory of strings,
        which this trace check needs: <first use>. Use refinement strategy SPIDER.")`. The first use names a declared
        symbol and its sort, or a term of the axioms or of the trace.
      - Exception: FIXED_PREFERENCES with an external solver uses the solver command from the settings. With z3 it
        works on `dev` today (baseline below), so it is not blocked. It is blocked like the others in the solver
        modes `Internal_SMTInterpol`, `External_SMTInterpolInterpolationMode` and
        `External_MathsatInterpolationMode`, when trace checks use a separate solver. Without a separate solver the
        trace check uses the ICFG's solver, which has already accepted the strings. Any other external solver without
        strings (e.g. a MathSAT command) fails loudly with its own error, naming the sort.
      - Caches: declarations are walked once per strategy factory (until a use is found); a formula without strings
        is not walked again.
    - **Test:** the same Boogie programs under WOLF, CAMEL, FOX and FIXED_PREFERENCES with SMTInterpol give that
      message. FIXED_PREFERENCES with external z3 gives the baseline verdicts. A program without strings under WOLF is
      unchanged.

### E2. IcfgBuilder: cvc5 as the solver of the ICFG for programs with regular expressions (user's request, 2026-12-23)

19. `CfgBuilder.constructAndInitializeSolver`: the solver of the ICFG does the simplifications, quantifier
    eliminations and predicate comparisons (Hoare triple checks while building the interpolant automaton).
    - **Today:** z3 with the settings' time limit (svcomp: `-t:4000`) answers none of these queries on regular
      expressions, so each waits 4–8 s (`StringRegex-safe`: most of its 400 s).
    - **Measured first for all string programs** (cvc5 as ICFG solver, SPIDER, `-ea`, 4 runs in parallel):
      cvc5 is 6–8× faster on regular expressions (`StringRegexInline` 211 s → 28 s, 116 s → 19 s) but slower on the
      other string examples (`StringCode-safe` 28 s → 89 s, `StringConcat-safe` 8 s → 51 s, `StringLoop-safe` 8 s →
      50 s, `StringOrder-*` 3–8 s → 450 s; `StringSearch` 26 s → 12–18 s). On `StringOrder` cvc5 answers a `str.<`
      Hoare triple unknown after its 12 s, the automaton then misses a trace, and SPIDER's cvc5 trace check on that
      trace runs until its time is up (386 s) where z3 proves it in 0.4 s.
    - **Change, therefore only for regular expressions:** new preference "Command for external solver for programs
      with regular expressions" (default: the existing `CVC5` command, `--tlimit-per=12000`; empty: off). Hook
      `chooseExternalSolverCommand`: it is used if the program declares a builtin `RegLan` type and the solver is
      external. New class `BoogieStringSorts` (ModelCheckerUtils) decides this from the Boogie `Unit`.
    - **Limit found:** cvc5 1.4.2 rejects every query with a free symbol of sort `RegLan` ("Regular expression
      variables are not supported", with any option); z3 answers unknown. So a program with a variable, constant,
      parameter, quantified variable or non-builtin function whose type contains `RegLan` (also via synonyms and
      arrays) keeps the normal command, and a log line names the type. `StringRegex` (variable `digit`) is such a
      program; the new pair `StringRegexInline` is the same program with the regular expression inlined.
    - **Test:** detection programs (synonym, array, constant, quantified variable, function, none) and the string
      examples, with `StringRegexInline`; programs without strings unchanged.
    - **Result (2026-12-23, load average about 28 on 8 cores from another session, so only same-moment pairs are
      timed):**
      - SPIDER, `-ea`: all 20 string examples give the expected verdict; cvc5 is the ICFG solver exactly for the
        `StringRegexInline` pair, z3 for the rest. `vc.py` confirms the new pair's verdicts with z3 and cvc5.
      - Paired, z3 against cvc5 as ICFG solver: `StringRegexInline-safe` 211 s → 28 s, `-unsafe` 116 s → 19 s.
      - Detection: synonym, array, constant, quantified variable and function keep z3 and name the type; the
        program with regular expressions only as terms gets cvc5; all proved.
      - 30 programs without strings under WOLF: same verdicts as the `dev` baseline (two that differed in the loaded
        batch, a z3 EOF and a timeout, agree when rerun paired with the baseline); no log line about regular
        expressions.
20. SPIDER's cvc5 trace check meets the same limit: on a free `RegLan` variable (e.g. after `havoc r`) the run stops
    with `AssertionError: SMTLIBException: Regular expression variables are not supported` instead of trying z3.
    No wrong verdict, but a lost one.
    - **Change (user's go-ahead, 2026-12-23):** `TraceCheckReasonUnknown.constructReasonUnknown` classifies exactly
      this cvc5 message as the new reason `UNSUPPORTED_REGLAN_VARIABLES`, category `KNOWN_IGNORE`. The trace check
      then reports unknown and the refinement engine tries the next module, z3. cvc5 ends its process after this
      error (exit code 1); the module's cleanup logs that and continues.
    - **Limit:** z3 decides such queries only where it needs no value for the `RegLan` symbol (unsatisfiable by
      congruence); a satisfiable membership in a free `RegLan` it answers unknown. So a violation through a free
      `RegLan` gives "unable to determine feasibility", never a wrong verdict.
    - **Test:** JUnit `RegLanVariableTest` (live cvc5 and z3): the cvc5 message is classified as above, a message that
      differs (no final period) keeps `UNKNOWN`, z3 proves the congruence query unsat and answers unknown on the
      satisfiable one. 4/4 pass three times in a row; on the old classes the classification test fails.
      End to end (SPIDER, `-ea`): `FreeRegLan-safe` is proved (cvc5, then z3), `FreeRegLan-unsafe` (in
      `plans/strata-strings/icfg-solver/`) gives "unable to determine feasibility"; `StringRegex-*`,
      `StringAxiom-unsafe` and `StringOrder-*` unchanged.

### F. StrataCfgReader (branch `strata-cfg-reader-strings`; writer fix in Strata `e132cd00`, 2026-12-23)

14. `CfgSmtReader.SUPPORTED_SORTS` lacks `String` and `RegLan`. `RegLan` occurs as a variable, array, constant and
    function sort.
    - **Change:** add both.
15. `CfgSmtReader.parseTerm` rejects any string literal (`stringLiteral` helper).
    - **Change:** remove both. A raw character outside ASCII in a literal is rejected by item 2; it is malformed
      SMT-LIB 2.6, so it becomes `Kind.SYNTAX` (plan said UNSUPPORTED), with the message naming the character.
16. `CfgSmtReader.unsupported(Term)` accepts only `BigInteger`/`Rational` constants.
    - **Change:** also accept a `QuotedObject` of sort `String`; update the class Javadoc.
17. Strata settings select the strategy per run, and WOLF now rejects strings (item 13).
    - **Change:** new `strata-Reach-Automizer_Strings.epf`, which is the Strata settings with SPIDER. The comparison
      harness uses it for programs whose census features include strings or regex.
17b. The reader builds the script of its ICFG itself (not through `CfgBuilder`), so item 19's choice must be made
    there too: the command for regular expressions if the export uses `RegLan` and declares no symbol whose sort
    contains it.
    - **Change:** new class `CfgSmtRegexUsage` decides on the JSON before the script exists. It reads only the SMT-LIB
      text (declarations, variable sorts, axioms, `assume` and assigned `term` of edges; labels and abstraction
      reasons are free text) and splits it into SMT-LIB symbols (skipping literals and comments, unquoting `|re.*|`).
      Regular expressions are the sort `RegLan` and the 16 theory functions on them (`str.in_re`, `str.to_re`,
      `re.none` … `re.^`). As `RegLan` is only written where a symbol or bound variable gets that sort, a file that
      mentions it keeps the normal command (errs towards z3). Hook in `StrataCfgSource.constructScript`.
    - A first version scanned every string of the file and matched every symbol starting with `re.`: it chose cvc5 for
      26 more files, among them programs without strings whose error label is `RegLan` or whose abstraction reason
      mentions `re.loop.` (found by comparing with the census). Test case `freetext-safe`.
    - Corpus (export 980e7773): 69 files use regular expressions, all among the string programs; 7 mention `RegLan`;
      62 get cvc5.
17c. `(_ char #xH)` (SMT-LIB 2.6) fails in the term parser (no hexadecimal index; SMTInterpol's theory has no `char`).
    - **Change:** `Smt27Rewriter` writes it as the literal of the same character; an index that is not 1–5 hexadecimal
      digits or above `#x2FFFF` is malformed (`Kind.SYNTAX`, named).
18. Merge `strata-strings` into the `strata-cfg-reader` stack. Expected conflicts: `scriptResult.cup`,
    `Scriptor`/`NonIncrementalScriptor` (streaming changes) and `StrategyFactory` (`getContentsOfTraceCheck`). WOLF's
    sort filter there stays; the guard runs before it.
- The printing of values (`StrataCfgTranslator`, `toStringDirect`) needs no change: canonical literals are Strata's
  own notation.

### Checked, no change needed

- Normal forms and simplification: `UnfTransformer`, `NnfTransformer`, `SmtUtils.unfTerm` (default `script.term`),
  `binaryEquality` (plain `=` for String).
- Polynomials: `PolynomialRelation.of` and `AffineTermTransformer` (sort-guarded; `str.len x` is an opaque variable).
- Simplifiers: `SimplifyDDA` and `PolyPac` (UNKNOWN means not redundant); `SimplifyQuick` (Boolean core).
- `TermClassifier`, transformulas, predicate factories, `PredicateUnifier`, all HTCs: the solver decides, and
  UNKNOWN is sound.
- QE for `String`/`RegLan` variables: DER handles equalities; the others are sort-guarded. A quantifier that cannot be
  eliminated stays, which is sound; only item 9 throws.
- Logic `ALL` (external solvers, IcfgBuilder, reader) includes strings. `:smt-lib-version 2.5` does not change how z3
  or cvc5 read escapes (checked).
- The reader's `SExpr` and `Smt27Rewriter` already lex 2.6 literals.
- Dormant: `EGraph.rankTermOfSizeOne` (`re.none`, `(_ char …)`), because equality propagation is off.
- `BvToInt*`, a mode not used here, fails loudly on strings.
- `IcfgToChcObserver.getLogics` has the same gap as item 10; noted only.
- `MappedTerm2Expression.translate(ConstantTerm)` throws for a `QuotedObject` like item 11, but only abstract
  interpretation uses it; noted only.
- An IcfgBuilder solver set to SMTInterpol fails loudly, naming the sort (`Unsupported internal sort: String`).

## Steps

On `strata-strings`:
0. `git fetch upstream`. Reset `strata-strings` to `upstream/dev` (done: `c37ba3cb27`). It had no commits of its own,
   and `strata-cfg-reader` is untouched. Save this plan as `plans/strata-strings.md` and the probe scripts as
   `plans/strata-strings/` (`run1.sh`, `cmp.py`, `show.sh`, `sv.py`, `scan.py`, `list.py`, `runbpl.sh`). Commit.
   Then a full build of this `dev` base (`makeFresh.sh -o linux -p Automizer`, jar `cmp`). It is the baseline
   deployment that later steps copy and patch, and gives the baseline verdicts of the Boogie string examples (step 4)
   and of the regression sample (step 8).
1. **Canonical string literals** (1, 2): JUnit, z3/cvc5 cross-check script, Library-SMTLIBTest and SMTInterpolTest.
2. **2.6 string lexing in the bridge** (3, 4): JUnit with real z3/cvc5 answers.
3. **Transfer and normal form** (6, 7): JUnit.
4. **SPIDER and the guard** (12, 13).
   - New Boogie examples in `trunk/examples/programs/strings/`, safe and unsafe variants. They use `str.++`,
     `str.len`, `str.at`, `str.substr`, `str.contains`, `str.prefixof`, `str.indexof`, `str.replace_all`,
     `str.is_digit`, `str.<`, `str.to_int`/`str.from_int`, `str.to_code`/`str.from_code`, and `str.in_re` with
     `re.*`, `re.range`, `re.union`, `re.opt`, `re.comp`, `(_ re.loop i j)` (literals via `str.from_code`). There is
     a loop and a quantified axiom. `StringInTermsOnly` uses strings only inside terms, without a variable or
     declared symbol of a string sort, to test the guard's walk over the trace.
   - Expected verdicts are checked with z3 and cvc5 directly (`plans/strata-strings/examples/vc.py`).
   - Each step from here: compile the plugin and `jar uf` into a scratch copy of a `dev` deployment.
5. **String values** (5, 8, 11):
   - JUnit `StringValueTest` (SMTSolverBridgeTest): string values from live z3 and cvc5, through `Scriptor` and
     `NonIncrementalScriptor`, are the canonical literals the constraints force (quote, backslash, `\u{0}`, `\u{e9}`,
     `\u{1f600}`); a `RegLan` value is refused.
   - Boogie counterexamples show string values; `StringValues` forces a quote, a backslash, `é` and U+1F600.
   - `plans/strata-strings/examples/replay.py` replays the values of every counterexample with z3: the values and
     the steps before the failing assertion must be able to violate it.
6. **QE fallback** (9): JUnit, and the QE suites old against new.
7. **Benchmark-dump logic** (10): JUnit; the guard and SPIDER rechecked on Boogie examples after the move to
   `StringSorts`.
8. **Full build and regression**:
   - `makeFresh.sh`, then `cmp` the product jars against `target`;
   - the JUnit suites of the touched plugins;
   - the Boogie string examples with `-ea`;
   - a sample of existing Boogie/C examples under WOLF: same verdicts as before.

On `strata-cfg-reader-strings`, after the writer's fix and re-export:
9. **Merge and reader** (14–18): full build, jar `cmp`; census (157/14 rejections → 0, no new kind); all 171 with
   `-ea`. Hand-written cfg-smt files test the symbols the corpus lacks (`""` inside a literal, `(_ char #x41)`,
   `re.diff`, `(_ re.^ n)`, a `RegLan` variable).
   - **Results (2026-12-23, export 980e7773, `strata-cfg-reader` 44633a36c3 as baseline, both full builds with
     70/70 product jars equal to `target`):**
     - Census of all 2,599 exports: baseline rejects 171 (strings 164, regex 7); this branch rejects none, with no new
       kind of rejection. Accepted 2,425 → 2,596 (3 cover results and 266 writer failures unchanged).
     - The 21 hand-written cases (`reader/cases`, `-ea`, Strings settings): all as expected. Among them are two
       datatypes with a String field, and `freetext-safe` (RegLan and re.loop only in a label and an abstraction
       reason: z3 stays the ICFG solver).
     - All 171 string programs, `-ea`, 120 s: 70 proved, 72 counterexamples, 24 unknown, 5 at the time limit. None
       fails an assertion or crashes. In one run the wrapper's kill at the limit ends z3 before Java (EOF in the
       trace check). The ICFG solver is cvc5 for 62, and z3 for the 7 that mention RegLan; in 4 of those SPIDER
       falls back from cvc5 to z3.
     - 60 random programs without strings (with an error location), Default settings, 120 s: same verdicts as the
       baseline. The one difference is the timeout kill again (e_f9650e5a9b, timeout in both).
     - Guard fix 1eecb3da75 (datatype declarations, reported by strata-cfg-reader-limitations; merged into
       strata-cfg-reader as f9c989dce5): e_0abbc50a51 SAFE again under WOLF.
10. **Verdict comparison** (no code): 171 programs, `TIMEOUT=600`, on mains power, against `strata verify`, check by
    check:
    - no proof where Strata fails a check, and no counterexample where Strata proves one;
    - every counterexample on a Strata-unknown check is read, confirmed with `check_cfg.py` when within the bound,
      and its values replayed;
    - the 5 writer-caused checks must be gone.
11. **Report** `plans/strata-strings-report.md`: census, verdict table, cvc5/z3 usage, frontend notes.

Each code step: `mvn -o -q compile`, JUnit, then a probe. CRLF files are edited with `newline=''`. No budgets or time
limits are added. Every catch logs and rethrows. New features go into new classes (`StringLiterals`,
`StringTheoryUsage`, `SpiderRefinementStrategy`); existing classes get only hooks.

## Baseline on `dev` (`c37ba3cb27`, full build, 69 product jars identical to `target`)

Boogie probe `s1.bpl` (builtin `String`, `str.from_int`, `str.++`, `str.len`; line 11 holds, line 12 fails), svcomp
64-bit Default settings with the strategy replaced:

| Strategy | First trace check | Result |
|---|---|---|
| WOLF | MathSAT | `SMTLIBException: Undeclared type: String` |
| CAMEL | SMTInterpol Craig | `AssertionError: … Unsupported internal sort: String` |
| FOX | Bitwuzla | `SMTLIBException: … bitwuzla … Received EOF on stdin` |
| FIXED_PREFERENCES (external z3) | z3 | counterexample at line 12 (right; svcomp settings stop there) |

## Results of step 8 (full build of `d3cb9ba2ac`, 2026-12-22)

- `makeFresh.sh -o linux -p Automizer`: all 69 Ultimate product jars identical to their `target` jars; the new
  classes `StringLiterals`, `StringSorts`, `StringTheoryUsage` and `SpiderRefinementStrategy` are in the product.
- Regression under WOLF (svcomp Reach settings, 120 s, without `-ea`), baseline against this build: 70 Boogie
  programs (toy, regression/bpl, quantifier, recursive) and 50 C programs (regression/c), all 120 with the same result
  (88 correct, 25 incorrect, 5 too complex, 2 unknown).
- Boogie string examples (18) with `-ea`:
  - SPIDER: all 18 as expected (`StringRegex-safe` in about 400 s); `replay.py`: all 8 counterexamples replay.
  - WOLF, CAMEL, FOX, FIXED_PREFERENCES with SMTInterpol: the named rejection.
  - FIXED_PREFERENCES with external z3: 15 as expected, no wrong verdict; `StringCode-safe` unknown (z3 answers
    unknown where cvc5 proves), the regex pair times out.
- JUnit:
  - Library-SMTLIBTest and SMTSolverBridgeTest: 74 tests pass.
  - Library-ModelCheckerUtilsTest, 42 classes each in its own JVM, old jars against new: same results except the
    three new string classes (pass only on new) and one test of `QuantifierEliminationDivModTodos` that failed on
    new with "Insufficient ressources" while three JVMs ran; alone it passes twice on old and new.
  - SMTInterpol suites: not rerun, `Library-SMTLIB` is unchanged since step 1 (results there).
- Follow-up (done as item 19, for programs with regular expressions but no `RegLan` symbols): on regular expressions the svcomp settings' simplification solver (z3 with `-t:4000`)
  answers no query, so every simplification, quantifier elimination and predicate comparison waits 4–8 s
  (`StringRegex-safe`: most of its 400 s). A faster unknown (e.g. cvc5 as the simplification solver for programs
  with strings) would be a separate setting.

## Probe results (all 171 programs, scratch tool with items 6 and WOLF-without-MathSAT patched, 120 s)

Compared check by check with `strata verify`:

| Ultimate | Strata | Checks |
|---|---|---|
| proved | pass | 306 |
| counterexample | fail | 107 |
| cover reached / not reached | pass / fail | 8 / 7 |
| proved | unknown / error / no label | 8 / 1 / 21 |
| unprovable or timeout | any | 39 (lost, sound) |
| counterexample | unknown or no label | 34, all read |
| **proved where Strata fails, or counterexample where Strata passes** | | **0** |

- 4 runs did not finish: the z3 trace check diverged (`e_070a9e1346`, `e_819effc8c1`, `e_d1de09a030`,
  `e_e8c4edb801`).
- Of the 34 counterexamples read, 29 are right. 5 checks in 4 programs are wrong for Core but right for the export:
  `e_f67636e919` [spurious], `e_4231e867fd` [gZero], `e_ecec8025f5` [Vfail], `e_6c27636733` [inBody, post].
  - Cause (writer): a `cpString` result of a declared function or constant is not constrained to a valid
    2-chars-per-code-point encoding, while parameters are.
  - Reported to `strata-core-cfg-export` on 2026-12-22 with a minimal reproducer. The report also asks whether the
    unmarked `StringsToSmt.Abs.N` / `CastU8Off` should carry `abstraction` (`e_6189dc36c3`, `e_d997addd91`).
- Corpus use: `String` in 171 programs; `RegLan` in 8 (variable, array, constant and function sorts).
  - Most used: `str.at`, `str.to_code`, `str.in_re`, `re.range`, `str.len`.
  - 363 `\u{..}` literals, including surrogates and `\u{5c}u{d800}`.
  - Absent: `""` inside a literal, `str.replace_all`, `str.is_digit`, `re.opt`, `re.diff`, `re.^`, `(_ char …)`.

## Frontends (notes)

- **Boogie:**
  - Works today for builtin types and functions (`type {:builtin "String"} string;`,
    `function {:builtin "str.len"} …`), which is the `dev` test vehicle.
  - Literals would need:
    - the grammar (`"ab"` is a syntax error today) and the type checker;
    - `Expression2Term` (`StringLiteral` → `script.string`; `AssertionError` today);
    - escape-aware printing.
- **C:** C strings are `char` arrays in Ultimate's memory model. SMT strings would only matter for a string.h model
  (`strlen`, `strcmp` as `str.*` over a heap abstraction): a memory-model design, not planned.

## Decisions (user, 2026-12-22)

- `strata-strings` is based on upstream `dev`; the reader part goes on a stacked branch.
- A new refinement strategy SPIDER, which always uses cvc5, then z3. WOLF is not changed; other strategies reject
  strings with a named reason.
- Canonical literals: hook in SMTInterpol's `Theory.string`, `equals`/`hashCode` on `QuotedObject`, logic in
  `StringLiterals`.
- The reader part is committed only after the writer's cpString fix, a re-export and a clean comparison.
