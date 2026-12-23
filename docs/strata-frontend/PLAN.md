# Strata Core frontend for Ultimate Automizer: implementation plan

Status: **steps 0-16 done; step 15 supports function-typed values and lambdas in the plugin, see `LAMBDAS.md`; step 16 measures the CFG route and closes small limitations, see `plans/strata-limitations.md`.** The exporter follows the design rule in [Who supports what](#who-supports-what). Limitations and design choices: `LIMITATIONS.md`. How the exchange between exporter and plugin works, with a worked example: `EXCHANGE.md`. Each later step ends with a commit and push. Steps 10 to 14 follow each other without waiting for approval, as decided on 2026-12-19.

Other languages through Strata (Python via Strata-Python, and Laurel) into Ultimate, measured on 20 December 2026: `python.md`. Solidity (Strata-Solidity) and Java (jverify), 21 December 2026: `other-languages.md`. The six branches that followed from it, combined and measured on 22 December 2026: `combined.md`.

## Context

[Strata](https://github.com/strata-org/Strata) is a Lean-based platform for intermediate verification languages. Its
Strata Core is a Boogie-like language (`.core.st`). Strata's own verifier, `strata verify`, checks each procedure alone,
replaces calls by contracts and cuts loops at their invariants. Automizer does neither, so it can decide programs that
Strata leaves `unknown`.

Goal: Automizer accepts `.core.st` files and reports results on Strata source lines.

A study preceded this plan:
- Results: `ultimate-fork/strata-study/STUDY-RESULTS.md`, outside this repository.
- Evidence: 116 Boogie probes run through Automizer, and their Strata twins run through `strata verify`.

The study references below (S1, E3, U1 and so on) point to that document's section 5; C1-C5 are numbered in the study's `04-comparison.md`.

## Decisions

| Question | Decision |
|---|---|
| Architecture | A **Lean exporter** writes Boogie (`.bpl`). A **thin Ultimate source plugin** runs it and feeds the result into the usual Boogie toolchains |
| Where the exporter lives | In this repository: `trunk/source/StrataToBoogie/`, a Lake package that depends on Strata |
| Meaning to verify | **Execution semantics.** Every procedure with a body is checked, with its `requires` assumed (Ultimate's library mode). Calls enter the callee's body, and loops are iterated. `opaque` and bodyless callees are known only by their contract |
| Calls | Ultimate's interprocedural analysis handles them natively, so the exporter does not inline. It only hides `opaque` bodies behind a contract-only declaration |
| Scope, in this order | Minimal (`SimpleProc`, `LoopSimple`, `CFGSimple`), then a tested commit, then the core subset, then datatypes |
| Base | `upstream/dev` at `bee4eecbde`; branch `strata-frontend` |
| Pins | Strata `f4cb73261`, which Strata-CLI `0534f77` also pins; Lean `v4.35.0` |
| Who supports what (19 December 2026, after step 8) | The exporter exports everything Strata supports; only the plugin rejects what Ultimate does not support. See the next section |

## Who supports what

This is a design decision, and it holds for every change of the exporter, the exchange format and the plugin. It is
the same rule as for Strata's `coreToCfg` export (Strata fork, `docs/CfgExport.md`, "Who supports what").

- **The exporter exports everything Strata supports.** Whatever `strata verify` accepts, `strataToBoogie` exports,
  with the same meaning. It never refuses or leaves out a construct because Ultimate might not handle it.
  - It fails only where Strata itself fails: on a program that does not parse or type-check (exit 1), or on a
    construct that Strata cannot verify either (exit 4, with Strata's message).
  - Constructs that Ultimate's Boogie grammar cannot express (lambdas, datatypes, `cover`, strings, sequences,
    sets, ...) are written as Boogie that Ultimate's parser reads: declarations and statements marked with
    `{:strata_...}` attributes, and SMT-LIB sorts and functions as `{:builtin}`, as Strata's own SMT encoding names
    them. `EXCHANGE.md` lists the markers once they exist.
  - Encodings that only exist because of Ultimate's limits, such as the datatype facts and the computed values of
    `rec` functions, may stay in the exporter only as additional true facts, marked as such, next to the faithful
    definitions.
- **The plugin rejects what Ultimate does not support.** `StrataCoreParser` checks the parsed Boogie for every
  marked or otherwise unsupported construct and answers `UnsupportedSyntaxResult` at its Strata range, naming it.
  - It never crashes on such a construct, and never ignores one, since that could change a verdict.
  - The guarantee "never a wrong verdict" (`LIMITATIONS.md` §1) is upheld there. So the rules that decide which
    datatype quantifiers, `rec` applications and scoped axioms are safe for Ultimate move into the plugin.

So whether a program can be checked depends only on the plugin and Ultimate. Support for a new construct is added
there; the exporter and the format change only when the format cannot express a construct yet.

**Steps 1 to 8 do not uphold this.**
- Their exporter refuses (exit 4) every construct in the census, `census.md`: 949 of the 2609 programs that Strata
  accepts, all of them constructs that `strata verify` handles.
- The exceptions are those Strata cannot verify itself:
  - polymorphic recursion ("not yet supported for SMT verification");
  - `rec` functions marked unverified, probably. Strata checks nothing for them; step 10 confirms this.
- These refusals were added in steps 1, 3, 4, 6 and 8.

Steps 10 to 14 bring the existing code in line with new commits, without rewriting the pushed history. While they
run, Automizer's results on the corpus must not change: every program the exporter refused before is rejected by the
plugin, for the same construct, at the same Strata range, until Ultimate supports that construct.

## Architecture

```
x.core.st ──► strataToBoogie (Lean) ──► x.bpl + x.bpl.map.json
                 │ parse + type-check with Strata's own code
                 │ selected Strata passes (precondElim, monomorphizeFunctions, ...)
                 └ exit 0 ok · 1 user error · 3 internal · 4 unsupported (JSON diagnostics on stdout)

StrataCoreSource (Ultimate ISource, files *.core.st)
  1. runs the exporter (MonitoredProcess; path is a preference, default: strataToBoogie on PATH)
  2. parses x.bpl with BoogiePLParser's exported parser → Boogie Unit (Check annotations added by that parser)
  3. replaces each node's location with the Strata range, using the .map.json (bpl line → .core.st range)
  4. maps exporter errors to SyntaxErrorResult / TypeErrorResult / UnsupportedSyntaxResult at Strata positions
  5. returns the Unit, so AutomizerBpl.xml and the other Boogie toolchains work unchanged
```

**Why a source map.** Ultimate's Boogie grammar allows attributes on `assert`, `assume`, `call` and labels, but not on
assignments, `havoc`, `requires`, `ensures` or `invariant`. The exporter therefore writes each statement and each spec
clause on its own line. A side file maps `.bpl` lines to Strata ranges.

## Translation rules

Each rule exists to avoid a pitfall the study found. Rules are added step by step. Up to step 9, anything not yet
supported is rejected by the exporter with exit code 4 and a Strata position. Steps 10 to 14 move these rejections
into the plugin ([Who supports what](#who-supports-what)).

| Strata Core | Boogie emitted | Pitfall avoided |
|---|---|---|
| `procedure P(x, inout y, out z)` with a body | `procedure P(x, y$in) returns (y, z)`; the body starts with `y := y$in`. `old y` → `y$in` | No globals: avoids `old` on parameters (E3) and the `old(g)` bug in entry procedures (E3b) |
| `call P(a, inout b, out c)` | `call b, c := P(a, b)` | |
| `free requires F` of the callee | Kept on the callee, plus `assume F` in the caller before the call | Order of `free requires` and `requires` (U1) |
| `opaque` procedure | Contract-only `procedure P`, used by callers, plus `procedure P$body` with the same contract and the body | Ultimate entering opaque bodies (S3) |
| Bodyless procedure | Contract-only declaration | |
| `lbl: { … }`, `exit lbl` | `goto lbl$exit_N`, with every label made unique. **Never `break`** | Ignored `break` labels (E1), repeated labels (E2) |
| `var x : T;` without a value | All locals hoisted with unique names; `havoc x` where the declaration was | Value kept across iterations (S2), same name in sibling blocks (C5) |
| `while` with invariants and `decreases` | `while` with `invariant`; `decreases m` becomes asserts (`m >= 0`, and a smaller value at the end of the body) | Checks without Boogie syntax (S4) |
| `cfg` body | Labels and `goto`. `branch` becomes two targets with `assume c` / `assume !c`. A `loopInvariant` becomes an `assert` at the block start | |
| `axiom`, `distinct` | Global axioms; `distinct` as pairwise `!=`. **Rejected** if declared after a procedure | Axiom scope (S1) |
| `lemma L` | Procedure `lemma$L` asserting the formula, never an axiom | S6 |
| `cover` | Rejected | S7 |
| Function with a body, not recursive | Boogie function with a body | |
| `rec function` | Uninterpreted function; Strata's termination lemmas kept as `lemma$` procedures (`adtRank` as `$size`); the value of each application to ground arguments, computed by Strata's evaluator, as an axiom. Any other application rejected (step 8; history in steps 4 and 8) | Contradictory axioms (S5), stack overflow (C2), false UNSAFE from an uninterpreted function |
| Function `requires`, safe operators | Strata's `precondElim` pass, which turns them into asserts | S4, short-circuit guards (U3) |
| `int.div`, `int.mod` | `/`, `%` (the same Euclidean SMT meaning) | |
| `int.divT`, `int.modT` | Functions `$divT`, `$modT` with bodies, as in Strata's SMT encoding (truncating, `modT(a, 0) = a`) | E5 |
| `bvN.op` | Functions with **`{:builtin}`**, never `{:bvbuiltin}`; `sMod` → `bvsrem`; extract `hi` + 1 | U2, E4, extract upper bound |
| `bvN.toUInt` | `{:builtin "bv2nat"}` | |
| `bvN.toInt`, `as_bvN` | Rejected; no working conversion found in Ultimate | |
| `Map K V`, `mapConst` | `[K]V`; `{:const_array}` function | |
| Polymorphic functions | Strata's `monomorphizeFunctions`, called from Lean. Polymorphic procedures and parameterised types are rejected | C1 |
| Datatypes | Abstract type, uninterpreted constructors, testers, selectors, a tag and a size function; ground facts about each datatype term the program mentions, assumed where it is used. Parametric datatypes rejected | C4 |
| Lambdas, `have`, Sequence, Set, strings, regex, heap API, `spec separation` | Rejected | C4 |

**Known semantic difference that stays.** Ultimate's maps are extensional. Strata's are not by default, but are with
`--use-array-theory`.

## Steps

After each step: build, run the step's tests, update this file's status, commit, push to `origin/strata-frontend`, and
ask before continuing.

### Step 0: plan (done)
Branch, worktree `ultimate-fork/ultimate-strata`, this file.

### Step 1: exporter, minimal subset (Lean)
- `trunk/source/StrataToBoogie/`: `lakefile.toml` requiring Strata at `f4cb73261`, `lean-toolchain` v4.35.0, executable
  `strataToBoogie`.
- Parse and type-check with Strata's API.
- A Boogie printer for procedures, `requires`/`ensures`, `int`/`bool` operators, assignment, `assume`, `assert`, `if`,
  `while` with invariants, and `cfg` bodies. Writes the source map and the exit codes.
- **Done.** Result:
  - 717 lines of Lean in `StrataToBoogie/{Names,Export,Driver}.lean`; usage and identifier renaming are in the
    package README.
  - A clean build compiles only these files (about 30 s), because `.lake/packages` is seeded with Strata-CLI's built
    dependencies at the same revisions. The package README explains this.
  - `tests/run_tests.sh` checks 11 golden cases: 7 exports and 4 rejections (exit 4 for `function` and `cover`, exit 1
    for a parse and a type error).
  - Automizer (deployed build, `AutomizerBpl.xml`) agreed with `strata verify` on every exported program:
    SimpleProc SAFE, LoopSimple SAFE (with both settings), CFGSimple SAFE, Features SAFE, Names SAFE, SimpleProcBroken
    UNSAFE, Calls UNSAFE (`Weak`), with `Strong` alone SAFE.
  - Changes against the plan:
    - `inout` was pulled forward from step 3, because `SimpleProc` needs it.
    - Ultimate reports a failing `ensures` on the procedure's header line, because its parser starts a clause's
      location at the empty `free` symbol. The source map has the clause's line; step 2 must use the clause's end line.
    - Rerunning the study's probes on this branch needs a build of it, so it moves to step 2.
- Tests as planned:
  - golden `.bpl` outputs for `SimpleProc`, `LoopSimple`, `CFGSimple`;
  - each output run through the deployed Automizer (`AutomizerBpl.xml`). Expected: SAFE, SAFE (with FPandBP
    settings), SAFE;
  - the `Strong`/`Weak` call example: SAFE and UNSAFE.

### Step 2: Ultimate plugin, minimal (the tested commit)
- Plugin `trunk/source/StrataCoreParser`, with `ISource` for `.core.st`, following the newest source plugin's file set:
  - `plugin.xml`, `MANIFEST.MF` (JavaSE-21, requiring `boogie.parser` and `lib.boogieast`), `pom.xml`;
  - an entry in `BA_MavenParentUltimate/pom.xml` and in `BA_FeatureUltimateCommon/feature.xml`.
- Preference for the exporter path. Process call, Boogie parse, location remapping, error results.
- Regression tests:
  - folder `trunk/examples/programs/regression/strata/`, verdict on line 1 (`//#Safe`);
  - a `StrataRegressionTestSuite`, since `.core.st` is not among the default input types;
  - the suite skips with a message when the exporter is missing.
- Full build (`makeFresh.sh`). `Ultimate -tc AutomizerBpl.xml -i SimpleProc.core.st` reports SAFE on Strata lines.
- Rerun the study's probes on this build: the branch starts from a newer `upstream/dev`.
- Map a failing `ensures` to its clause, not to the procedure header (see step 1).
- **Done.** Result:
  - Plugin `StrataCoreParser` (bundle `…source.stratacore`), about 770 lines of Java.
    - Preferences for the exporter path and for keeping the generated `.bpl`.
    - Spec clauses are looked up by their end line, all other nodes by their start line.
    - `MANIFEST.MF` also needs `com.google.gson` and `com.github.jhoenicke.javacup`.
  - Registered in the parent POM, in `BA_FeatureUltimateCommon` and in UltimateRegressionTest's manifest.
  - `makeFresh.sh -o linux -p Automizer` builds it in 386 s.
  - Manual runs on the new build give every expected verdict, on Strata lines:
    - a failing `ensures` is reported on its clause;
    - rejected input gives `UnsupportedSyntaxResult`, `SyntaxErrorResult` or `TypeErrorResult` at the Strata line;
    - a missing exporter gives an error that explains how to install it.
  - `StrataRegressionTestSuite` over `trunk/examples/programs/regression/strata/` passes 18 of 18. It skips when the
    exporter is not on PATH.
    - It needs the bundled z3 (4.15.4) first on PATH: with z3 5.1.0, LoopSimple fails with "out of memory".
    - Unsupported constructs have no verdict keyword in Ultimate's test framework, so they are checked by hand.
  - Probe rerun on this build: all 133 runs match the study, verdicts and reported lines (`probe-rerun.md`).
  - Open issues:
    - A missing exporter or an internal exporter error is an error result, which Ultimate counts as "no result".
    - Non-ASCII exporter messages are garbled by the process wrapper.
    - Traces show the generated Boogie (step 5).

### Step 3: core subset A, procedures and control flow
- `inout`, `out`, `old`; calls and `free requires` order; `opaque` split; bodyless procedures.
- `exit` and labels; local hoisting, renaming and `havoc`; `decreases`.
- Axioms with the scope check; `const` with a value; `distinct`; `lemma`.
- Tests: regression twins of `s01a`, `s06a`, `s10a`, `s30a`-`s30c`, `s31a`, `s31b`, `s32a`-`s32c`, `s34a`, `s35a`-`s35e`,
  `s36a`. Expected verdicts follow the execution semantics, and each file states where they differ from `strata verify`.
- **Done.** Result:
  - New:
    - `opaque` procedures: a contract-only `P`, plus `P$body` holding the body;
    - arguments in Strata's parameter order: `call a, b, c, d := M(x, b, d)`;
    - `type T;`, `const` with and without a value, functions without a body, `axiom`, `distinct` (pairwise `!=`);
    - `lemma L` as `procedure lemma$L` asserting the formula;
    - the axiom scope check.
  - Parameters and locals now avoid the names of global constants.
  - Golden tests: 28 of 28 pass. Regression folder: 29 files, each with its stated verdict.
    `StrataRegressionTestSuite` (mvn): 58 run, 0 failures. No Java changes were needed.
  - Where Automizer differs from `strata verify`, by design:
    - `s06a_body_callee`: SAFE where Strata says `unknown`, because the call enters the body;
    - `s31a_uninit_in_loop`: UNSAFE where Strata says `unknown`, because the loop is executed, not cut.
  - Open issues:
    - The scope rule also rejects an axiom that follows only bodyless procedures, though that would be safe to accept.
    - Strata prints a Lean backtrace on stderr for a `distinct` over non-constants; the exit code is still 1.

### Step 4: core subset B, expressions and types
- `int`/`real` operators incl. `divT`/`modT`; safe operators and function `requires` via `precondElim`.
- Non-recursive and `rec` functions; maps and `mapConst`; quantifiers and triggers.
- Bitvectors; type synonyms and abstract types; `monomorphizeFunctions`.
- Rejection messages for everything else.
- Tests: twins of `s04c`, `s08a`, `s08b`, `s08g`, `s37a`, `s38a`, `s39a`-`s39e`, `s44`, `s07`, `s_lemma`,
  `s_inline_function`.
- **Done.** Result:
  - The exporter runs Strata's `eraseAscriptions`, `termCheck`, `precondElim` and `monomorphizeFunctions` passes.
  - New:
    - functions with bodies; `divT`/`modT` as functions `$divT`/`$modT` matching Strata's SMT encoding; `real`;
    - safe operators and function `requires` as guarded asserts (the short-circuit guard survives, `s08g`);
    - maps and constant maps (`{:const_array}`);
    - quantifiers; triggers are kept only if every term is an uninterpreted function application or a map select;
    - bitvectors through `{:builtin}`, with `sMod` as `bvsrem`, `extract` as `[hi+1:lo]`, and `toUInt` as `bv2nat`;
    - type synonyms; polymorphic functions monomorphized.
  - Rejected with a position: strings, sequences, sets, lambdas, datatypes, the heap API, polymorphic procedures,
    parameterised types, `bvN.toInt`, `as_bvN`.
  - **`rec` functions are rejected, by your decision.** Commit `92ce61a1e3` encoded them as a defining axiom guarded by
    the termination lemmas. That gave correct verdicts, but z3 cannot build a model for such an axiom (checked
    directly: the axiom for `sum` alone gives `unknown` after about 10 s). So every satisfiable query ran into the
    12 s solver timeout: `s39c`/`s39d` took 90-220 s, and `s39d` under FPandBP ran z3 out of memory.
    - A Dafny-style fuel encoding did not help.
    - Bounded unrolling was fast, but gives a false UNSAFE for claims that need more unfoldings.
    - Step 7 revisits this. Their twins `s39a`-`s39d` are in that commit; `s39e` (an unguarded recursive axiom)
      stays.
  - Strata's generated lemmas count for the axiom scope rule (`RejectAxiomAfterCheck`).
  - Golden tests: 42 of 42 pass. Regression folder: 27 new files, each with its stated verdict. Two differ from
    `strata verify` by design: `s37a_map_ext` (Ultimate's maps are extensional) and `s37b_map_const_wrong`
    (UNSAFE, where Strata says `unknown`).
  - `StrataRegressionTestSuite` (mvn, 60 s timeout): 112 run (56 files, two settings), 0 failures, in 111 s.

### Step 5: results
- Obligation labels in result messages.
- A backtranslator (subclass of `DefaultTranslator`) that maps renamed identifiers (`y$in`, hoisted locals, `$exit`
  labels) back in counterexamples.
- Exporter diagnostics shown at Strata positions.
- **Done.** Result:
  - **Messages** name the Strata obligation: `assertion keeps_value can be violated` (was `assertion with attributes
    "{ :label "keeps_value" }" can be violated`), `postcondition next`, `precondition x_pos of Step`, `loop invariant
    i_le`, `lemma bad_lemma`. Generated checks say what they check, e.g. `check init_calls_Int.SafeDiv_0 (precondition
    of Int.SafeDiv: divisor is not zero)`. The exporter writes the text into the source map as `check`; the relocator
    puts it on the Check, so the kind of each check, and with it every verdict, is unchanged.
  - **Counterexamples** use Strata names and lines (`StrataBacktranslator`, a `DefaultTranslator`):
    - `g$in` is shown as `old(g)`, `t$v2` as `t`, `x$v2` as `x`, `$dec1` as `decreases`;
    - `g := g$in` and the measure bookkeeping are hidden;
    - if two variables would get the same name, the trace shows `x@L<line>`;
    - if the translation fails, the Boogie trace is kept and the error is logged.
  - **Source map format:** `{"lines", "procedures", "globals"}`, with a `variables` table per procedure (Boogie name →
    Strata name, kind, line). Documented in `StrataToBoogie/README.md`.
  - **Errors:** a missing exporter, an internal exporter error, unparsable Boogie or a malformed map give an
    `ExceptionOrErrorResult` (`StrataExporterException`); the CLI line names it.
  - **Two core changes**, in their own commit so they can be upstreamed or dropped:
    - `MonitoredProcess` copies process output as bytes; it used to cut every non-ASCII character to one byte. ASCII
      output, such as every solver's, is unchanged.
    - `ResultSummarizer` names the error in the CLI line instead of "Toolchain returned no result". No script in the
      repository parses that text.
  - **Tests:** a regression file can say `//#Result: text` and `//#NotInResult: text`; five new `results_*` files use
    this. Golden tests: 42 of 42 pass. `StrataRegressionTestSuite`: 122 run, 0 failures.
  - **Open issues:**
    - quantified variables (`x$q0`) are not renamed;
    - the `assume` for a free requires and `havoc x` for a local without a value still show in traces;
    - statements stay in Boogie syntax (`call g := Step(g, …)`);
    - when Ultimate merges two Checks, the custom message is lost;
    - a type error's CLI line still says "no result", as for Boogie type errors.

### Step 6: datatypes
- Axiomatisation of constructors, testers, selectors, injectivity and exhaustiveness. Recursive and mutual datatypes.
- Tests from Strata's datatype examples.
- **Done.** Result:
  - **Measured first.** Ultimate's Boogie has no datatypes. Quantified axioms for constructors, testers and selectors
    failed in the same way as `rec` functions: an injective constructor forces an infinite sort, so z3 builds no
    model. On small programs they gave timeouts, z3 out of memory, or `unknown`, after 60-300 s.
  - **Chosen encoding: ground facts.** Constructors, testers, selectors, a `tag` and a `size` function are
    uninterpreted. For each datatype term the program mentions, the exporter assumes facts that hold for real values:
    - the tag range;
    - each tester ⇔ its tag;
    - `isC(t) ==> t == C(sel(t)…)`;
    - selectors of a constructor term;
    - `size(C(…a…)) > size(a)`, which refutes cycles;
    - for enums, `t == Red || t == Green`, also for fields of finite datatypes.

    The facts go before the statement that uses the term, at loop heads, and into contracts as
    `free requires F; requires F ==> P`, quantifiers and axioms. They are hidden in traces.
  - **Sound.** Every fact is true in the term algebra (tag = constructor index, size = height), so assuming one cannot
    prove a false claim.
  - **Rejected, by your decision:** a quantifier over a datatype that needs a witness to be proved, such as `exists`
    in an `assert`, `ensures`, invariant or lemma, or a negated `forall` there. Any datatype quantifier in a function
    body is rejected too, and so are parametric datatypes. `rec` functions stay rejected.
  - **Remaining false UNSAFE** (`dt_assume_vacuous`): an assumption that is false only because of a value the program
    never mentions, e.g. `assume forall k :: isCons(k) ==> head!(k) != x`, which `Cons(x, Nil)` refutes. The code
    after it is unreachable, yet Automizer reports a counterexample there. Closing this would mean also rejecting
    datatype `forall`s in `assume`, axioms and `requires`.
  - **Tests:** 23 datatype regression files, including 4 copied from Strata's tests; each takes 2.5-8 s. Two differ
    from `strata verify`:
    - `dt_list_wrong` is UNSAFE where Strata says `unknown`, because Strata cuts the loop;
    - `dt_assume_vacuous` is UNSAFE where Strata says `unknown` (the gap above).
  - **Counts:** golden tests 50 of 50. `StrataRegressionTestSuite`: 168 run, 0 failures.
### Step 7: evaluation
- Run all `.core.st` programs of Strata's examples and tests through Automizer and `strata verify`.
- A table of agreements and differences, each explained; this file updated.
- **Done.** Result in `evaluation.md`, scripts and raw results in `eval/`.
  - **Corpus:** 2865 distinct Core programs from Strata `f4cb73261`.
    - Full set (410): the `Examples`, the `.core.st` files under `StrataTest`, and the programs embedded in
      `StrataTest/Languages/Core/Examples`.
    - Coverage set (2455): every other embedded program, run through the exporter only.
  - **Full set:** 205 exported, 137 unsupported, 35 heap API, 33 that Strata rejects itself.
    - Automizer on the 205: 143 SAFE, 55 UNSAFE, 5 timeouts, 2 errors.
    - Agreement with `strata verify`: 186 (91 %). **The tools never give opposite verdicts**, and every UNSAFE names
      a check that Strata fails too.
    - The 19 differences: 6 by design (calls, loops, map extensionality), 7 where Automizer is weaker (timeouts, an
      Ultimate exception on alternating quantifiers), and 6 where Strata is weaker (`unknown` where Automizer is
      right). No known gap was hit and no exporter bug was found.
  - **Coverage set:** 1376 of 2455 exported (56 %). Leaving out the programs Strata rejects, 1581 of 2609 over both
    sets (61 %).
  - **Top rejected features:** strings/regex 184, lambdas 149, sequences 119, `cover` 90, datatype witness 89
    (83 of them from the termination lemmas of `rec` functions), `rec` 80, parametric datatypes 75, polymorphic
    procedures 70.
  - **Findings, not fixed:**
    1. heap-API programs get exit 1 with Strata's advice to use `--heap-api on`, rather than exit 4 "unsupported";
    2. a string-valued `@[loopInvariant]` on an unreachable `cfg` block gives exit 1;
    3. Ultimate throws on alternating quantifiers (not the frontend).
  - **Open decisions:**
    - **`rec` functions:** 164 programs are rejected only because of `rec`.
      - The axiom encoding of `92ce61a1e3` decides 23 of them, but 26 of the 27 programs that apply the function time
        out.
      - Bounded unrolling would cover 118 by construction (84 never apply the function, 34 only to ground
        arguments).
      - Suggested: treat `rec` like datatypes. The function stays uninterpreted, Strata's termination lemmas are kept,
        `adtRank` maps to `$size` (which removes the termination-lemma rejections), the values of ground applications
        are assumed, symbolic applications in checked positions are rejected, and there is no defining axiom.
    - **Datatype assumption gap** (`dt_assume_vacuous`, step 6):
      - only 2 exported programs have a datatype quantifier in an assumed position, both in an `axiom`;
      - the stricter rule would lose those 2 and change 3 step-6 regression files.

### Step 8: closing the gaps found in steps 6 and 7, and documentation
Your decisions after step 7: adopt the stricter datatype rule, fix the two exporter findings, encode `rec` functions
without a defining axiom, and document the limitations and the design choices behind them.
- **Datatype quantifiers:** also reject a datatype quantifier that an assumption needs a witness to refute (a `forall`
  in `assume`, an axiom, a `requires` the callee assumes, a free clause). This closes `dt_assume_vacuous`.
- **`rec` functions:**
  - the function stays uninterpreted and Strata's termination lemmas are kept, with `adtRank` mapped to `$size`;
  - for each application to ground arguments, the exporter computes the value and assumes it as a fact;
  - any other application is rejected, because an uninterpreted function can take values the real one never takes,
    which gives false UNSAFEs;
  - there is no defining axiom.
- **Findings 1 and 2 of step 7:** heap-API programs become exit 4 "unsupported"; a string `@[loopInvariant]` on an
  unreachable `cfg` block no longer fails the export.
- **Evaluation rerun** with the step-7 scripts; `evaluation.md` gets the new numbers.
- **`LIMITATIONS.md`:** every limitation and every design choice, each with its reason and evidence.
- **Done.** Result:
  - **Datatype rule:** `checkWitnesses` now tracks whether a formula is proved, assumed or both.
    - A datatype quantifier is rejected where it has existential force and is proved, or universal force and is
      assumed (`assume`, axioms, free clauses, a `requires` the callee assumes). In a position that is both, either
      force is rejected.
    - A `forall` in a check, and an `exists` in an assumption, stay allowed.
    - `dt_assume_vacuous` is now the golden rejection `RejectDatatypeAssumeVacuous`. Corpus cost: exactly the
      2 programs predicted.
    - The nullary size fact is now `size(C) >= 0`, so every `$size` fact is an instance of Strata's rank axioms.
  - **`rec` functions** are uninterpreted, with no defining axiom.
    - The value of each ground application is computed by Strata's own evaluator (`LExpr.evalCounted`, 1M steps)
      and written as an axiom, e.g. `axiom fib(14) == 377;`. If the precondition is false there, no axiom is
      written.
    - Termination lemmas are kept, with `adtRank` as `D$size`. Their rank hypotheses, datatype `forall`s that the
      witness rule rejected (83 of step 7's 89 witness rejections), are dropped. Dropping a hypothesis only makes a
      lemma harder to prove, and the `$size` facts still prove structural recursion. That no true lemma is reported
      violated this way is argued, not proved (`LIMITATIONS.md` §1.3).
    - Rejected: symbolic applications, values the evaluator does not reach, and `rec` functions without parameters.
  - **Step-7 findings:** heap-API programs give exit 4, detected with Strata's `withHostedHint`. A `loopInvariant`
    on an unreachable `cfg` block is dropped first, as Strata's `cfgLoopElim` does.
  - **Evaluation, before → after:**
    - exported: 1581 → 1660 (61 % → 64 % of the programs Strata accepts);
    - full-set agreement: 186/205 → 190/213, still with no opposite verdicts;
    - datatype-witness rejections: 89 → 8;
    - `rec`-only programs exported: 0 → 80 of 164 (40 SAFE/pass, 28 UNSAFE/fail).
  - **`LIMITATIONS.md`** was written by an agent that had not seen these notes, checking claims against the code and
    tests. Five contradictions it found were fixed: the `rec` rule here, the study reference, a stale test comment,
    a code comment, and the exporter README's claim about suffixes in traces.
  - **Counts:** golden tests 67 of 67. `StrataRegressionTestSuite`: 176 run, 0 failures.

### Step 9: census of unsupported constructs (done)
- **Exporter:** `--all-unsupported` lists every refused construct of a program, not only the first. Normal mode is
  unchanged: on all 2865 corpus programs the exit codes are those of step 8, and the 1660 exports are byte-identical.
- **`eval/census.py`** runs the census on the corpus, groups follow-up entries with their cause, and prints the
  tables.
- **`census.md`** has the results: what each feature blocks alone, and in which order supporting them would unblock
  the most programs (strings 154, lambdas 156, `cover` 110, sequences 117, ...).
- **Design rule:** after the user's decision, this step also wrote down [Who supports what](#who-supports-what).
  With it, the census is the list of the exporter's refusals that steps 10 to 14 remove.
- **Tests:** the 67 golden tests pass.

### Step 10: the support checker in the plugin (done)
- **Plugin:** `StrataSupportChecker` runs after the Boogie parser and before relocation. It reads the exporter's
  `{:strata_...}` markers (`EXCHANGE.md` §2.4) and rejects, each as an `UnsupportedSyntaxResult` at its Strata
  location:
  - an axiom or `distinct` after the first procedure or lemma (Strata's axiom scope);
  - a datatype quantifier that needs a witness (`LIMITATIONS.md` §4.4), with the polarity rules of the exporter;
  - `rec` functions that are unverified, without parameters or without a body; applications of `rec` functions to
    arguments that are not ground; ground applications whose value Strata's evaluator does not compute.

  It also drops what Ultimate cannot use: the `rec` definitions, and the rank hypotheses of termination lemmas.
- **Exporter:** none of these rules is left in it. It writes every axiom and `distinct` in Strata's order, marked;
  `rec` functions marked, each with its definition as a marked axiom; the values of ground applications marked, and
  the ones it does not compute as `{:strata_rec_no_value "why"}`; datatype declarations marked; termination lemmas
  with their full hypotheses, marked. The source map marks the lines whose formula is a value or condition
  (`"value": true`), which the witness rule needs.
- **Same Boogie for Ultimate.** On the corpus (step 7's 2865 programs):
  - All 1659 programs that step 8 exported still export, and the plugin accepts each of them. After the markers are
    removed, 1623 exports are the text of step 8 plus the `rec` definitions. The other 36 differ only in the hypotheses
    of termination lemmas. For all 1659, Ultimate's Boogie printer gives the same program from the plugin's output as
    from step 8's export (the 36 compared one by one, the 1623 in bulk).
  - The 81 programs that step 8 refused for one of these rules now export, and the plugin rejects each for the same
    construct. Its location is the Strata range of the Boogie line that contains the construct: the statement,
    clause or declaration, which contains the exporter's old range. In 34 programs it is the same line; in 47 the
    construct starts later in a statement or declaration that spans several lines.
  - One program that step 8 exported is now refused, `e_dc85c8067c`: the body of its `rec` function applies a
    lambda, and the exporter, which now writes `rec` definitions, does not write lambdas before step 13.
- **Tests:**
  - 20 exporter tests became `Plugin*` tests: the exporter writes the program, and a regression test
    `unsupported_*.core.st` with the new first line `//#Unsupported` checks the plugin's rejection and its message.
  - Golden tests: 67 of 67 pass. Regression suite: 216 tests (108 files, two settings), 214 pass. The 2 failures were a
    wrong line in one test's expected message, since fixed; that file passes on its own under both settings.

### Step 11: what Boogie can express (done)
- **Exporter:**
  - **Polymorphism:** type parameters are written as Boogie's: `type T a;`, `function f<a>(x: a): a`,
    `procedure P<a>(x: a)`, `procedure lemma$L<a>()`, and on the quantifier that binds a type variable nothing else
    binds. A datatype with type parameters gets polymorphic functions; its nullary constructors are functions
    (`Nil<a>()`), and it gets no facts.
  - **No refusal for polymorphism.** `monomorphizeFunctions` needs monomorphic procedures and lemmas. A program with
    a polymorphic procedure or lemma (also one that Strata generates) is not monomorphized, and neither is one whose
    monomorphization fails; the export keeps the type parameters.
  - **`cover`:** `assume {:strata_cover "l", b} true;`, which changes nothing if read as Boogie.
  - **Top-level block commands:** `procedure {:strata_block} $block1()`, a procedure like any other.
  - **`bvN.toInt`:** a helper with a body over `bv2nat`.
  - **`as_bvN`:** an uninterpreted function with the axiom
    `$bv2natN($int2bvN(x)) == x % 2^N`. Ultimate's SMT layer does not know SMT-LIB's `int2bv` (tested: "Unknown
    function symbol int2bv").
- **Plugin:** `StrataSupportChecker` rejects type parameters (once per Strata range, so a datatype gives one
  rejection, not one per function) and `cover`.
- **Corpus:**
  - The 1740 programs that step 10 exported give byte-identical `.bpl` and source maps.
  - 272 more programs export.
  - The plugin rejects 268 of these 272 and accepts 4:
    - three with top-level blocks: two have no specification, and the third verifies;
    - one with bit-vector conversions, where Ultimate times out building the control-flow graph (the `as_bv8` axiom).
- **Tests:**
  - Golden tests: `RejectCover`, `RejectTypeParams`, `RejectDatatypeParams` and `RejectPolyProc` became `Plugin*`;
    `PluginPolyLemma`, `TopLevelBlock` and `BvConversions` are new; `RejectBvToInt` and `RejectAsBv` are gone.
    68 of 68 pass.
  - Regression suite: five new `unsupported_*` files; new `top_level_block` (UNSAFE), `bv_signed` and `bv_from_int`
    (SAFE). 232 runs (116 files, two settings), 0 failures.

### Step 12: Strata's own types, operators and literals (done)
- **Design choice: name, don't interpret.** The plan said to map strings, sequences and sets to SMT-LIB builtins.
  Strata has five string carriers with their own operators (`CpStr.Length`, `U8Str.At`, ...), sets encoded by
  axioms and many sequence operators, and Ultimate parses string literals only in attributes. So the exporter
  instead writes each of Strata's own types, operators and literals that Boogie lacks as an uninterpreted
  declaration with a marker that names it exactly:
  - `type {:strata_type "string"} string;`, also `Sequence $a0`, `Set $a0`, `regex`, and `bv $a0` for `bv bool`;
  - `function {:strata_op "Str.Length"} $strata$Str$2ELength($x0: string): int;`, with the signature and type
    parameters from Strata's factory;
  - `const {:strata_string "smt", 97, 98} $lit1: string;` for `"ab"`, exact for every carrier; other literals as
    `{:strata_literal "text"}`.

  They go with the helpers, each with the Strata range of its first use. Mapping them to SMT-LIB is left to the
  plugin, if Ultimate ever supports these theories.
- **Plugin:** `StrataSupportChecker` rejects each marked declaration, at its first use, naming the theory.
- **Corpus:** the 2012 programs that step 11 exported give byte-identical exports. 338 more export, plus the one with
  `bv bool` after a fix; the plugin rejects all of them. The only exporter refusals left are lambdas and
  function-typed values, and the heap API.
- **Tests:** `RejectString`, `RejectSequence` and `RejectSet` became `Plugin*`; `PluginStrings` is new (literals with a
  quote, a backslash and a newline; regular expressions). Golden 69 of 69. Regression: `unsupported_strings`,
  `unsupported_sequence`, `unsupported_set`; REGRESSIONCHECK.

### Step 13: lambdas, function-typed values and the heap API (done)
- **Lambdas.** The type `A -> B` is the marked type `arrow A B`. A lambda is lifted to `$lambdaK`, a function of
  the bound variables around it and the program variables it reads, marked `{:strata_lambda}`, with a defining axiom
  marked `{:strata_lambda_def}` over `$apply`, the marked application of a function-typed value. A function used as
  a value, or partially applied, is its eta-expansion; one applied to more arguments than it takes uses `$apply` for
  the rest. The defining axiom's body is parenthesized (`f == (a && b)`).
- **The heap API.** A program that Strata's type checker refuses only for undeclared heap vocabulary is read again
  as `strata verify --heap-api on` reads it: Strata elaborates the heap to ordinary Core datatypes and functions,
  which are exported as any others. Strata's heap well-formedness errors are exit 1 (13 corpus programs, the same
  error as Strata's). A `spec separation(h)` contract is exit 4, as `strata verify` refuses it.
- **Plugin:** `StrataSupportChecker` rejects lambdas, `$apply` and `arrow`; the polymorphism check skips these
  declarations, and the lambdas' axioms. Elaborated heap declarations have no Strata range, so their rejections are
  at line 1.
- **Also fixed:** a map type as an argument of an applied type is parenthesized (`arrow ([int]int) bool`); two
  corpus programs had given Boogie syntax errors.
- **Corpus:** the 2350 step-12 exports are byte-identical. The remaining 259 export, and the plugin rejects all of
  them. **The exporter refuses no corpus program any more**: every program is exit 0, or exit 1 where Strata
  refuses it too.
- **Tests:** `RejectLambda`, `RejectHeapApi` became `PluginLambda`, `PluginHeapApi`; new `PluginLambdas`,
  `HeapWellFormed`. Golden 71 of 71. Regression: `unsupported_lambda`, `unsupported_heap_api`; REGRESSIONCHECK.

### Step 14: evaluation (done)
- **Exporter:** on all 2865 corpus programs it exports the 2609 that Strata accepts and refuses none (no exit 4). The
  other 256 are exit 1 with Strata's own error, as in `strata verify`; 22 of them pass the type check and fail one of
  Strata's passes.
- **Plugin census** (`eval/plugin_census.py`, `census.md` step 14): the plugin accepts 1663 programs (64 %) and
  rejects 946, with no `ExceptionOrErrorResult`. Against step 8: 4 more accepted (top-level blocks, `as_bv8`), 1 fewer
  (`e_dc85c8067c`: the plugin rejects a lifted lambda that only a dropped `rec` definition uses; stricter than
  needed, which the rule allows).
- **Automizer, full set:** every SAFE, UNSAFE, TIMEOUT and ERROR of step 8 is unchanged, and the 206 decided programs
  report the same checks at the same Strata lines. 5 heap programs now get Strata's `heapWellFormed` error (exit 1)
  instead of the heap-API refusal, as `strata verify --heap-api on` does; 1 top-level block without checks is now
  SAFE (Strata: all pass, 0 obligations). Agreement 191 of 214; no opposite verdicts.
- **Next for Ultimate**, by the census's greedy order: lambdas and function-typed values (146 programs alone),
  strings (119 more), sequences (110), `cover` (115), then polymorphism.
- **Scripts:** `eval/analyze.py` takes the feature of a rejected program from `plugin_census.csv`; `eval/results.csv`
  is the step-14 state.
- **Docs:** `evaluation.md` "Step 14", `census.md` step 14, `LIMITATIONS.md` (state after step 14: §1, §3.1 now
  the plugin's rejections, §6, §7), exporter README exit codes.

### Step 15: function-typed values and lambdas in Ultimate (done)
First in `census.md`'s greedy order (258 programs, 146 blocked by them alone). Only the plugin changes. Design,
expressiveness against Strata, soundness and results: `LAMBDAS.md`; the plan: `plans/strata-lambdas.md`.
- **Plugin:** `StrataSupportChecker` stops rejecting lambdas, `$apply` and `arrow`, checks the bodies of lambda
  definitions like function bodies, and rejects instead each quantifier over a type that contains a function type
  (Strata reports such models as unknown), except the bound variables of the lambda definitions. The new
  `StrataLambdaEncoder` turns `arrow A B` into `[A]B` and `$apply(f, a)` into `f[a]` (Strata's own SMT encoding),
  inlines functions whose signature has a function type, beta-reduces applications of lambda terms, drops unused
  definitions, and gives the remaining ones Strata's trigger. Programs without a function type pass unchanged.
- **Decision (user):** keep Strata's quantified definitions and let z3 time out on them, with no extra solver
  option. Ground instances of the definitions were examined afterwards and not done: the form first proposed is
  unsound, the sound choice form proves nothing, and the injective form is sound only under strong conditions
  (`LAMBDAS.md` §7 item 1).
- **Tests:** 9 `lambda_*` regression files and `unsupported_lambda_quant`, from a matrix of constructs (probes in
  `lambda-probes/`); `unsupported_lambda` became `lambda_eta`; `unsupported_heap_api` expects its remaining
  rejections. `StrataRegressionTestSuite`: 260 run, 1 failure (`LoopSimple`, pre-existing with assertions on).
  Golden 71 of 71.
- **Results:** the plugin accepts 1777 of 2609 corpus programs (+114). On the 114, Automizer agrees with Strata on
  66, decides 4 that Strata leaves unknown, times out on 34 (the definitions that stay), and gives no opposite
  verdict.
- **Docs:** `LAMBDAS.md`, `census.md` step 15, `LIMITATIONS.md` (§1.3, §3.1, §4.6, §5.2, §5.3, §6, §7), `EXCHANGE.md`
  §3, plugin README.

### Step 16: limitations, with the CFG route first (done)

- The plan is `plans/strata-limitations.md` (branch `strata-limitations`). It was decided on 2026-12-20: small,
  sound steps, and the CFG route first.
- **CFG route** (branch `strata-limitations`, from `strata-cfg-reader`):
  - census A0 (`census.md` step 16);
  - writer fixes in Strata-fork `cfg-export`, reported and checked (A1);
  - the cancellation is kept when a killed solver's stack cannot be restored (A2);
  - rejections, type errors and exceptions are named on the CLI line (A5).
  - `cover` came from `strata-cfg-reader` (U8). Strings went to the session `strata-strings`.
- **Boogie route** (branch `strata-limitations-boogie`, from `strata-ultimate-bugfixes`):
  - bound variables are shown by their Strata names in traces (B2a, `StrataBoundNames`);
  - the `assume` of a callee's free requires is left out of traces (B2b);
  - this documentation (B5).
  - The other planned items were already done there: alternating quantifiers (task D), over-approximation (task B)
    and axiom scope (task C).

### Steps 10-14: the exporter exports everything Strata supports (overview)
Each step moves a group of refusals from the exporter to the plugin. Afterwards the exporter writes the construct,
and the plugin rejects it with the message and Strata range the exporter used before.

| Step | Constructs | How the exporter writes them |
|---|---|---|
| 10 (done) | Mechanism. The guards that only exist for Ultimate's sake: axiom or `distinct` after the first procedure, datatype quantifiers that need a witness, `rec` applications that are not ground or whose value is not computed | The plugin gets a support checker over the Boogie AST. The exporter writes scoped axioms with their scope marked, and the faithful `rec` and datatype definitions as marked axioms next to the facts. The witness and ground rules move into the checker |
| 11 (done) | What Boogie can express: polymorphic procedures, lemmas and functions, parametric types and datatypes, `cover`, top-level blocks, the remaining bit-vector conversions | Boogie type parameters, `assume {:strata_cover "l", b} true`, `{:strata_block}` |
| 12 (done) | Strings, regular expressions, sequences, sets, other map operations | Marked uninterpreted declarations that name Strata's types, operators and literals (see step 12) |
| 13 (done) | Lambdas and function-typed values; the heap API | Lambdas lifted to functions with a defining axiom, marked. The heap API elaborated by Strata, as with `--heap-api on` |
| 14 (done) | Evaluation | The census finds no exporter refusal except where Strata fails. Automizer's results on the corpus are the same as in step 8. Documents updated |

After step 14, the order of `census.md` decides which constructs Ultimate should support first, now in the plugin.

## Verification, per step
- **Lean:** `lake build strataToBoogie` and golden tests; Automizer on the emitted `.bpl`.
- **Java:** `mvn -o -q compile` per plugin, and a full build when plugin metadata changes. Then the Strata regression
  suite and a manual run on `.core.st` files.
- **Cross-check:** for each regression file, record `strata verify` next to Automizer's verdict, using the twins
  already in `strata-study/strata-runs/`.

## Risks
- **Moving target:** Strata's syntax and Lean API change often. Pinned to `f4cb73261`; updating the pin is a separate
  step.
- **Build cost:** the exporter compiles Strata and its dependencies, several GB and a long first build. Ultimate's CI
  has no Lean, so the Strata tests skip there.
- **Pass contracts:** Strata's CLI refuses phase lists that keep calls and loops. The exporter calls the passes as Lean
  functions and must establish their preconditions itself, for example by rejecting polymorphic procedures before
  `monomorphizeFunctions`.
- **Ultimate behaviours to re-check on this branch:** the probes ran on `c47cc6e229`, and this branch starts from a
  newer `upstream/dev`. Step 2 reruns the relevant probes.
