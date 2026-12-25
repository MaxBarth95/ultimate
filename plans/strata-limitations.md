# Strata frontend: address the limitations, one at a time, with the CFG route first

## Context

`docs/strata-frontend/LIMITATIONS.md`, `census.md` and `PLAN.md` (branch `strata-lambdas`) list what the Strata
frontend cannot do yet. Those documents describe the **Boogie route**: `strataToBoogie`, then `StrataCoreParser`.

A second route exists, the **CFG route**. Strata-fork `coreToCfg` writes `cfg-smt` (Strata's own SMT encoding), and
`StrataCfgReader` reads it. It lives on branch `strata-cfg-reader`, worktree `ultimate-strata-cfg`, and its last
report is `plans/strata-cfg-reader-u6-report.md`.

**Decisions (user, 2026-12-20):**
- The CFG route is the focus.
- CFG-reader fixes and Ultimate-core fixes go on branch `strata-limitations` (worktree `ultimate-strata-limits`),
  made from `strata-cfg-reader` at `9c2c58fc05`, so as not to collide with the session `ultimate-cfg-reader-decls`,
  which works in `ultimate-strata-cfg`. It is merged back into `strata-cfg-reader` later.
- Boogie-only limitations get only the small sound fixes. The rest are documented as "use the CFG route".
- `cover` and strings, regex and sequences are in scope, each as its own step with a design note first.

**Rules for every step:**
- Small and sound. Never a wrong verdict, false SAFE or false UNSAFE.
- Over-approximate only where a counterexample is then reported as unknown.
- Never swallow an exception.
- One step, one commit. After each step: verify, report, wait for go-ahead.
- Push only on the user's word.

## Rating: which route profits

"Corpus" is census step 15 (Boogie route): programs that use the construct, and in brackets those blocked by it
alone. The CFG column is from A0 (`strata-cfg-reader-census.md`): the reader accepts 2,318 of 2,599 exports, and
rejects only strings, regular expressions and `cover`.

| Limitation (LIMITATIONS.md) | Boogie route | CFG route today | Profits | Action |
|---|---|---|---|---|
| Quantifier over a function type (36; 18) | rejected | **possible false UNSAFE**: LambdaLift's `$__spuriousModels` marker is not in `isAbstractionMarker`, so `coreToCfg` drops it (`CoreToCfg.lean:182`) | CFG (soundness) | **A1** |
| Hoare-annotation simplify fails on `pop` after a killed z3: ERROR instead of SAFE | 2 programs | same core code | both | **A2** |
| Nullary constructor of a parametric datatype (`Nil`) parsed again without `(as Nil S)`: ERROR | — | 11 programs (A1) | CFG | **A2b** (fixed on the base branch) |
| `cover` (128; 92) | rejected | reader rejects format v2: 126; 110 | CFG (Boogie later) | **A3**, after A4 |
| `cover` in dead code | rejected | **wrong SAFE**: the writer drops the cover (2 programs, A0) | CFG (soundness) | reported to writer |
| Strings (221; 117), regex (51; 1), sequences (133; 88) | rejected | strings 170; 102, regex 54; 1, both 52 more; sequences pass (Strata's axioms) | CFG | **A4**, before A3 |
| CLI line says "no result" for a type error | yes | same `ResultSummarizer` | both | **A5** |
| Alternating quantifiers (`Statements2TransFormula.skolemize:674`) | 3 programs ERROR | fixed in U6c (`TransFormulaBuilder`) | Boogie | **B1** |
| Trace names `x$q0`; free-requires `assume` shown in traces | yes | own traces | Boogie | **B2** |
| Symbolic `rec` (88; 57), `rec` value not computed (19; 3), datatype witness (106; 8), function-type quantifier | rejected | exact (equations and native datatypes as axioms), may time out | Boogie | **B3**: accept, counterexample becomes unknown |
| Axiom after first procedure (48; 25) | rejected | n/a (axioms per graph) | Boogie | **B4**: bodyless procedures don't count |
| Polymorphism (173; 49 / 71; 47 / 35; 15 / 37; 0) | rejected | writer: declared sorts, copies, `par` datatypes | (CFG done) | doc only |
| Sets (29; 24), map ops (20; 1) | rejected | pass (A0) | (CFG done) | doc only |
| SMT datatypes in Boogie2SMT, datatype values in traces | facts | native (U7) | (CFG done) | doc only |
| Lambdas held in state time out (34 of 114) | yes | same definitions | — | doc only (user decision, LAMBDAS.md §7) |
| Merged checks lose message; nonlinear and `LoopSimple` timeouts; CI without Lean; Strata pin; execution vs modular semantics | — | — | — | doc only |

## Phase A: CFG route and Ultimate core (worktree `ultimate-strata-limits`, branch `strata-limitations`)

### A0. Baseline census of the CFG route (no code change)
- Build with the `ultimate-build-test` skill, then cmp product jars with target jars (stale `~/.m2`).
- Run the reader's census over the 2,609 programs with the writer's current exports (Strata-fork `cfg-export`
  `d6138393`). This is the census still pending after U7/U6c. Classify each `UnsupportedSyntaxResult` by cause.
- Output: the CFG column above with numbers, in `plans/strata-cfg-reader-census.md`. Confirm these claims:
  - sets and map operations pass the reader;
  - polymorphism passes, except parametric `define-sort`;
  - `rec` and datatypes are exact.
- This also fixes the order of A3 and A4 by how many programs each would unblock.
- Time on mains power only, `TIMEOUT=600`.

### A1. Soundness: spurious-model markers in `coreToCfg` (done by the writer session, Strata-fork `6bb8c8c8`)
- **Probe first.** Run `unsupported_lambda_quant.core.st` (strata-lambdas regression folder) and a variant whose
  only violation needs the quantifier through `coreToCfg`, then Ultimate. Expected today: the edge has no
  `abstraction`, and a false UNSAFE is possible.
- **Fix in the writer** (Strata-fork `cfg-export`, `Strata/Backends/CFG/CoreToCfg.lean`):
  - `abstractionOf` also maps `Core.spuriousModelsLabel` to an abstraction;
  - a lemma that carries `spuriousModelsField` gets an `abstraction` on its edge, as `strata verify` reports its
    model as unknown.
- The reader needs nothing: an `abstraction` edge already gets `Overapprox` (`CfgSmtReader.java:452`).
- The Strata-fork is the writer session's area. Before editing there, ask whether to fix it here or to report it.

### A2. Ultimate core: simplify after a killed solver
- **Reproduce** with `e_e6fde1c4c1` or `e_1481977309` (LAMBDAS.md §8.2) on the CFG route, else on the Boogie route.
- **Fix the bookkeeping**, not the symptom: `UndoableWrapperScript.restore()` / `SmtUtils.simplify`
  (`Library-SmtLibUtils/.../SmtUtils.java:192-260`). After `Scriptor` killed and restarted z3 (`wasKilled`,
  `restartAndReplay`), pop only the levels that still exist.
- No `catch` that hides an error. If the annotation cannot be simplified, the existing `ToolchainCanceledException`
  path stays.
- Expected: SAFE instead of ERROR, no other verdict changes.
- **Done (2026-12-21).**
  - **Cause:** the global toolchain timeout fires during `SIMPLIFY_DDA` of the Hoare annotation, and the solver
    process is killed. `Scriptor.pop` lowers its own level and then fails writing `(pop 1)`, while the wrappers
    above it (`UndoableWrapperScript`, `HistoryRecordingScript`, `DiffWrapperScript`) count only after the inner
    `pop` returns. `restore()` then pops a level that no longer exists, and its `SMTLIBException` replaces the
    `ToolchainCanceledException`.
  - **Fix:** first, in `SmtUtils.simplify`, a failed `restore()` was attached to the cancellation as a suppressed
    exception. **Replaced (user, 2026-12-23)** by the fix of task H on `strata-ultimate-bugfixes` (`d6d57902cb`:
    `Scriptor` counts a push or pop only once the solver has confirmed it). `SmtUtils` is back to its original.
  - **Result:** on the Boogie route, `e_e6fde1c4c1` and `e_1481977309` give TIMEOUT at 60 s instead of ERROR, and
    `e_e6fde1c4c1` is SAFE at 300 s (66 s in all). On the CFG route the annotation is not computed, so both are
    SAFE before and after, and the A1 probes are unchanged. Both routes profit only where a timeout lands in this
    simplification.

### Writer: mutual `rec` blocks lose their definitions (wrong UNSAFE, reported 2026-12-21)
- **Fixed by the writer in `083a1549`** (2026-12-21). The cause was broader: any recursive function with a body and
  without per-constructor axioms is uninterpreted in the SMT, in `strata verify` too, which decides such goals only
  by its evaluator. The export now unfolds calls on values as the evaluator does, and marks every edge that still
  applies such a function with `abstraction`. In the rerun all 3 wrong UNSAFE are gone; for the one new opposite
  verdict see the census notes.
- `rec function a ... function b ...;`: both are declared, but neither definition is exported. This gives a wrong
  UNSAFE in `e_18a5fd18e6`, `e_90ecdd1d4a` and `e_a439bea141` (see the census notes, A1 rerun).
- This is the writer session's fix. Once the re-exports are ready, rerun the 40 accepted mutual-block programs.

### A2b. Parametric nullary constructors in the CFG route
- **Already fixed on the base branch** (2026-12-21). After rebasing onto `strata-cfg-reader` `55ce6e3e4f`, all 11
  programs get a verdict that agrees with `strata verify`, check by check. The ERROR came from the old branch point
  `9c2c58fc05`. No change on this branch.
- **Reproduce** with `e_297a493a36`: the trace check throws `SMTLIBException: ambiguous function declaration
  reference ... Nil`, when a term is printed and parsed again (script transfer to the trace-check solver).
- **Fix** where the term is printed or parsed: a nullary constructor whose sort is not determined by its arguments is
  written `(as Nil S)`. This is U7's change for the bridge's parser, extended to where this term is read.
- Expected: the 11 programs found so far get a verdict; compare with `strata verify`. These are `e_297a493a36`,
  `e_9eb63d4fc9`, `e_dc5feee5ab`, `e_e26782b316`, `e_21c312b979`, `e_43b8c3f599`, `e_533ab775a6`, `e_aeba4cd03f`,
  `e_c42194ce86`, `e_c5ce1d4940` and `e_d168c4a2ad`. The constructors are `Nil`, `PNil` and `LeafX`.

### A3. `cover` (format v2) in the reader (design note first)
- **Done by the session `ultimate-cfg-reader-decls`** on `strata-cfg-reader` (`607375da1e`, report `55ce6e3e4f`).
  This branch now includes it after the rebase. No change on this branch.
- **Design note**: section in the step report, approved before code. Semantics (CfgExport.md "Meaning"):
  - a cover location is covered if some run reaches it, and each cover has its own verdict;
  - reached only through `abstraction` means unknown.
- **Proposed encoding:**
  - The reader accepts version 2, and each cover location becomes an error location whose `Check` has an
    ASSERT spec with a "cover" message.
  - `StrataCfgSource` registers a result transformer (`IResultService.registerTransformer`, as in
    `PEAtoBoogieObserver`). A counterexample at a cover becomes "covered", a positive result. A proof that it is
    unreachable becomes "not covered", a failure. An `Overapprox` trace stays unknown.
  - The program's overall result follows from the transformed per-check results.
- Needs `Stop after first violation = false` in `strata-Reach-Automizer_Default.epf`; check it is already set.
- **Tests:** a reachable cover, an unreachable cover, and a cover reached only through a call contract (unknown),
  each next to an `assert`.

### A4. Strings, regular expressions, sequences in the reader (design note first)
- **Moved out (user, 2026-12-22):** the session `strata-strings` (worktree `ultimate-strata-strings`, branch
  `strata-strings` from `strata-cfg-reader` `44633a36c3`) plans broad string and regular-expression support in
  Ultimate, listing every point that must change. Not done on this branch.
- **Design note**, checked on probes before code:
  - Ultimate's script under `Logics.ALL` knows `String` and `str.*` (SMTInterpol `Theory.java:1236`). Does it
    parse `RegLan`, `re.*` and string literals?
  - `Seq` has no SMTInterpol theory: declare it, or keep it rejected?
  - Which solvers decide it: z3, cvc5. SMTInterpol has no string interpolation, and the WOLF sort filter from U6a
    must exclude it.
- **Change:**
  - `SUPPORTED_SORTS` gets the sorts the probes show to work;
  - the string-literal rejection (`CfgSmtReader.java:575`) is lifted for them;
  - whatever does not work stays rejected, named.
- **Tests:** strings SAFE and UNSAFE, a regex membership, and a sequence if supported. Then census delta and
  verdicts against `strata verify` on the newly accepted full-set programs: no opposite verdicts.

### A5. CLI line for type errors (`ResultSummarizer`)
- Name the type error instead of "no result", as commit `adf672e593` did for other errors. Tiny, both routes.
- **Done (2026-12-23).** Before, an `UnsupportedSyntaxResult`, a `TypeErrorResult` and an `ExceptionOrErrorResult`
  all ended in "Toolchain returned no result.".
  - `UnsupportedSyntaxResult` and `TypeErrorResult` now set `SYNTAXERROR` with "short: long" as the description,
    e.g. `Unsupported Syntax: The sort String is not supported (...)` and
    `Type Error: Type mismatch (int != bool) in x := true;`. The prefix stays "Unsupported Syntax", which
    `AutomizerTestDir.sh` greps for.
  - `ExceptionOrErrorResult` names the error, with the same hunk as `adf672e593` on the frontend branches, so that a
    merge stays clean.
  - Checked: a CFG string rejection, a SAFE program, an UNSAFE program, and a Boogie type error.
  - Both routes profit: on the CFG route every rejection (281 in A0) printed "no result".


## Phase B: small Boogie-route fixes (worktree `ultimate-strata`, branch `strata-lambdas`)

**Status 2026-12-23:** most of Phase B was done meanwhile by other sessions, on `strata-ultimate-bugfixes` and
`strata-frontends-merged` (`docs/strata-frontend/frontend-branches-report.md` there):
- B1 is task D (`9d96b7f456`). Checked here with the three programs: they now agree with `strata verify`.
- B3 is task B (`strata-overapprox`), with a setting and more constructs.
- B4 is task C (`strata-late-axioms`), the exact scope encoding.
- A2 is also covered there by task H (`d6d57902cb`, `Scriptor` counts a pop only once z3 confirms it). The change
  on this branch is then defensive only: a failed restore no longer replaces the cancellation.
- **Open: B2** (`$qN` names and the free-requires `assume` in traces) and B5 (documents).
- Phase B works in worktree `ultimate-strata-boogie-limits`, on branch `strata-limitations-boogie` from
  `strata-ultimate-bugfixes` `b6070448ad` (user, 2026-12-23).
- **B2a done** (`f48935b1cd`): bound variables are shown by their Strata names (`StrataBoundNames`), except where
  that name clashes with another identifier of the quantifier. Two tests were added, and the regression folder
  under the three settings passes (552 runs).
- **B2b done** (`d102bb022e`): the free-requires `assume` is marked `generated "freeRequires"` and hidden from
  traces. `StrataSupportChecker` skips the witness check only for `datatypeFacts`, so free preconditions are still
  checked. In the golden tests only the marker changes in three source maps. The regression folder passes
  (552 runs), with a new trace check in `s10a_free_requires_control`.
- `havoc x` for `var x;` stays: it is Strata's own declaration (LIMITATIONS §5.1 says so).
- **B5 done** (branch `strata-limitations-boogie`): LIMITATIONS §7.1 (the CFG route per open item), census step 16
  and the PLAN status. **The round is complete.** Nothing is pushed.

### B1. Alternating quantifiers in `Statements2TransFormula.skolemize`
- When the prefix starts with ∃ and alternates, keep the formula unskolemized, as for a ∀ prefix. This mirrors
  U6c's `TransFormulaBuilder` fix.
- Test: `EqualitySimplification.lean#21`, `#29`, `e_db16a34963` get a verdict, which matches Strata or is unknown.

### B2. Trace names
- `StrataNames.GENERATED_SUFFIX` also strips `$q[0-9]+`.
- In the exporter, `emitCall` (`Export.lean:1348`) emits the free-requires `assume` with
  `generated := some "freeRequires"`, so the backtranslator hides it.
- `havoc x` for `var x;` stays: it is Strata's own declaration. Document that.
- Tests: a `results_*` regression with `//#NotInResult: $q0`; golden `FreeRequires` updated.

### B3. Over-approximate instead of reject: counterexample becomes unknown
- One mechanism for symbolic `rec` applications, `rec` values not computed, datatype witness quantifiers and
  quantifiers over function types. In each, the encoding has more models than Strata, so SAFE is sound and only a
  counterexample is suspect (LIMITATIONS §4.4, §4.5; LAMBDAS §5.3). Strata does the same (`$__spuriousModels`).
- In `StrataSupportChecker`, these rejections become a flag. If it is set, the plugin puts an `assume true;` with an
  `Overapprox` annotation at the start of every procedure body. `CfgBuilder` keeps such an `assume true`, and a
  counterexample through it is reported as UNKNOWN.
- `rec` unverified, without parameters or without a body stays rejected (vacuity, 2 programs).
- Tests: the `unsupported_*` files of these four become `//#Unknown` or `//#Safe` with their verdict; one UNSAFE
  program per construct becomes UNKNOWN. Census rerun: accepted count, no opposite verdicts on the full set.

### B4. Axiom scope: bodyless procedures don't count
- `checkAxiom` uses the first procedure or lemma **with a body**. Sound: a bodyless procedure yields no obligation
  in either tool, and every procedure that is checked is declared after it. This is the PLAN step 3 open issue.
- Test: golden or regression `axiom_after_bodyless` (SAFE); `PluginAxiomAfterProc` still rejected.

### B5. Documents
- `LIMITATIONS.md`:
  - §1.2 steps;
  - §3.1 counts;
  - §5;
  - §7 with a "CFG route" column (from A0) and the doc-only items marked "use the CFG route" or "decided";
  - §6 numbers.
- Also update `census.md` step 16 and the status in `PLAN.md`.

## Verification (per step)
- Build with `ultimate-build-test`, `mvn -o -q compile` for single plugins, and a full build when metadata changes.
  Then cmp the product jars.
- CFG route: the step's probe files, kept as regression inputs, and the census delta against A0. Verdicts against
  `strata verify` on changed full-set programs; no opposite verdicts.
- Boogie route: `tests/run_tests.sh` (golden) and `StrataRegressionTestSuite`, where only `LoopSimple` with `-ea`
  may fail. Then `eval/plugin_census.py` before and after the step.
- z3 4.15.4 first on `PATH`; timings on mains power only.

## Critical files
- CFG reader: `ultimate-strata-cfg/trunk/source/StrataCfgReader/src/.../stratacfg/{CfgSmtReader,StrataCfgSource}.java`
- Writer: `Strata-fork/Strata/Backends/CFG/CoreToCfg.lean`, `Strata/Languages/Core/PipelinePhase.lean` (marker)
- Core: `Library-SmtLibUtils/.../SmtUtils.java`, `UndoableWrapperScript.java`;
  `Library-ModelCheckerUtils/.../boogie/Statements2TransFormula.java`; `ResultSummarizer`
- Boogie route: `StrataCoreParser/.../{StrataSupportChecker,StrataNames,StrataCoreSource}.java`,
  `StrataToBoogie/StrataToBoogie/Export.lean`
- Docs: `docs/strata-frontend/{LIMITATIONS,census,PLAN}.md`, `plans/strata-cfg-reader-*.md`

## Two branches (user, 2026-12-23)

The CFG route is the one to use; the Boogie route keeps its own branch. Each branch has the new fixes and features
that matter for it. Nothing is pushed.

**CFG: `strata-cfg-reader`** (worktree `ultimate-strata-cfg`). No Boogie frontend (`StrataCoreParser`,
`StrataToBoogie`, `docs/strata-frontend`).
- `strata-limitations`: A0 census, A1 writer checks, A5 named CLI line. A2 uses the `Scriptor` fix below instead of
  the `SmtUtils` change (`623164fd02`, user's choice).
- `strata-cfg-reader-strings` up to `1eecb3da75`: string and regex support (session `strata-strings`), with its
  guard for native datatypes. Without that guard every program with a datatype ended in an
  `UnsupportedOperationException` (33 of the 85 below); reported to and fixed by that session.
- Ultimate core fixes from the Boogie side, cherry-picked without their Boogie-route files:
  - `adf672e593` (`MonitoredProcess` only; its `ResultSummarizer` hunk is already in A5);
  - `f4e0329b4c` (`TraceAbstractionStarter` only);
  - `d6d57902cb` (`Scriptor`);
  - `eb676f9efc` (`QuantifierOverapproximator`);
  - `81e6bcb1ee` (overapproximation does not stop the analysis);
  - `58d376dce9` (SMTInterpol interpolant checker).
- Left out as Boogie-only: `FunctionInliner` (`cba7c12208`, `151b580a26`), `{:const_array}` (`6b03a88304`),
  `Statements2TransFormula.skolemize` (`9d96b7f456`; the CFG route has its own fix in `TransFormulaBuilder`).

**Boogie: `strata-frontends-combined`** (worktree `ultimate-strata-combined`).
- `strata-limitations-boogie` (B2a, B2b, B5);
- `smt-bv-int-solver-dialects` (the exporter emits `bv2nat`; the CFG branch has the same commits as cherry-picks);
- A5 (`ResultSummarizer`, cherry-picked).
- Not taken, as not relevant to the Boogie route: CFG reader, `cover`, native datatypes, WOLF solver choice (the
  Boogie route runs the default strategy), strings (the exporter rejects them).

**Verification:**
- Both branches: full build, all 70 product jars identical to their `target` jars; each product contains only its own
  Strata plugin.
- CFG: the 85 A1 exports (60 s, against the A1 baseline and `strata verify`):
  - 20 SAFE and 24 UNSAFE unchanged;
  - 12 UNKNOWN become SAFE: Strata fails none of their checks;
  - 2 UNKNOWN and 1 TIMEOUT become UNSAFE: every reported check fails or is unknown in Strata;
  - 1 UNKNOWN becomes TIMEOUT; none is opposite, none ends in an error.
  The fix `1eecb3da75` was patched into the product (`StringTheoryUsage`, compiled against the product's jars).
- CFG: the 20 Boogie string examples under SPIDER with `-ea`: all as their `//#` marker. `OverapproximationThenViolation`,
  `QuantifiedAssumeAuxFunction` and `QuantifiedAssumeAuxFunctionWrong` under the four `regression/bpl` settings with
  `-ea`: all 12 as expected.
- Boogie: exporter golden tests, 71 pass; Strata regression folder, 192 files × 3 settings: all as the suite expects
  (6 `TypeErrorResult` for `//#SyntaxError`, which the suite accepts).

### Merge of the remaining branches (user, 2026-12-24)

The two routes stay on separate branches; both are pushed.

- **`strata-cfg-reader`** gets `21f1b8547a` (strings and regular expressions in the reader), by fast-forward to
  `strata-large-scale-test` `766548d090`, the build of the large-scale test; and the six `BvIntConversion-*.bpl`
  regression programs of `bv-int-conversion-solver-dialects`.
- **`strata-frontends-combined`** gets `dev` (`c37ba3cb27`, array elimination), the same six programs, and the z3 memory
  limits of `492ab9b383`.
- The datatype testers (`08ba8def83`) are not on the Boogie branch, which has no native datatypes.

### Patterns in the trace check (user, 2026-12-25)

- **`strata-cfg-reader`** gets `5240e08f41` (`IteRemover` and `NnfTransformer` support quantified formulas with a
  `:pattern`), by fast-forward to `strata-annotated-term`. Three Python programs of the large-scale test ended in an
  `UnsupportedOperationException`; they now run into the 180 s timeout. Details: `plans/annotated-term-ite-remover.md`.
- Not on `strata-frontends-combined`: on the Boogie route the CFG builder drops the patterns before the trace check.
- Tested with the two changed classes patched into the product of the large-scale test; no full build yet.
