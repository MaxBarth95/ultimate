# Step 7: evaluation (rerun in steps 8 and 14)

All of Strata's Core programs were run through the exporter. The full-comparison set also went through Automizer
(via the plugin) and through `strata verify`. Scripts and raw results are in [`eval/`](eval/); the generated
programs and logs are not kept.

Step 8 changed the exporter (`rec` functions as ground facts, the stricter datatype rule, heap API as exit 4, string
`loopInvariant`s on unreachable `cfg` blocks), and the evaluation was rerun with it. The numbers below are those of
step 8. Where the comparison helps, the step-7 numbers are kept as "before step 8".

Steps 10 to 13 moved every refusal that Strata does not share from the exporter to the plugin. Step 14 reran the
evaluation with that state: see [Step 14](#step-14-rerun-after-the-exporter-exports-everything) below. Its result is
that no Automizer verdict changed. The rest of this document keeps the numbers of step 8. `eval/results.csv` holds
the step-14 state; the step-8 version is in the history of this file (commit `979b266cb2`).

With `AutomizerBpl.epf`, Automizer stops at the first violation. The UNSAFE programs were rerun with
`AutomizerBpl-Strata.epf`, which reports every violation: see [All violations](#all-violations-automizerbpl-strataepf).

## Step 14: rerun after the exporter exports everything

**What changed since step 8.** The exporter now exports every program that Strata accepts. What Ultimate does not
support is rejected by the plugin (`StrataSupportChecker`), with an `UnsupportedSyntaxResult` at the Strata range,
as the exporter's exit 4 was before. The heap API is elaborated by Strata, as `strata verify --heap-api on` does.

**Run.** `eval/run.sh` with the step-14 exporter and plugin, reusing the step-8 `corpus.csv`, `standalone.csv` and
`strata.csv` (Strata is pinned to the same commit, so its results cannot change). Then `eval/plugin_census.py` on
all programs that Strata accepts (`census.md`, step 14), and `eval/analyze.py`, which now takes the feature of a
rejected program from `plugin_census.csv`.

**Exporter, on all 2865 programs.**

| Outcome | Full set | Coverage set | Both | Step 8 |
|---|---|---|---|---|
| exported | 377 | 2232 | **2609** | 1660 |
| refused as unsupported (exit 4) | 0 | 0 | **0** | 949 (906 + 43 heap API) |
| Strata's own error (exit 1), as in `strata verify` | 33 | 223 | 256 | 256 |

The 2609 exported programs are exactly the programs that Strata accepts. The 256 with exit 1 include 22 that pass
`strata verify --type-check` but then fail one of Strata's passes (termination checks, a `cfg` `loopInvariant`), with
the same error as in `strata verify` (`census.md`, step 14).

**Plugin, on the 2609 exported programs:** 1663 accepted (64 %), 946 rejected. Against step 8's exporter, 4 more
programs are accepted (top-level blocks, `as_bv8`) and 1 fewer (`e_dc85c8067c`, a lambda in a `rec` body that is
never applied; `census.md`, step 14).

**Automizer on the full set (410 programs), against step 8.**

| Step 8 → step 14 | Programs |
|---|---|
| SAFE → SAFE | 145 |
| UNSAFE → UNSAFE | 61 |
| TIMEOUT → TIMEOUT | 5 |
| ERROR → ERROR | 2 |
| rejected → rejected (now by the plugin) | 163 |
| parse or type error → the same | 28 |
| rejected (heap API, exit 4) → Strata's heap error (exit 1) | 5 |
| rejected (top-level block) → SAFE | 1 |

- **No verdict changed.** For all 206 SAFE and UNSAFE programs, the checks that Automizer reports, with their Strata
  lines, are identical to step 8 (field `ult_detail`). Their total run time was 1715 s, against 1899 s in step 8
  (median 8.0 s both times).
- **The 5 heap programs** (`CounterFixtures/AllocationChoice`, `AllocationReserve`, `QuantifiedFootprint`, `Refresh`,
  `UnallocatedLocationEquality`) now get Strata's own `heapWellFormed` error, the same that
  `strata verify --heap-api on` reports. They were "not standalone" in step 8 already.
- **The new SAFE** is `e_f5015ee333`, a top-level block command without checks. `strata verify` passes it with 0
  obligations, so the two tools agree.
- **The other 30 heap programs** of the full set are now exported, and the plugin rejects them, mostly for
  parametric datatypes, lambdas and datatype quantifiers that Strata's heap elaboration introduces.

**Agreement:** 191 of 214 programs (89 %), against 190 of 213 in step 8. The 23 differences are the same programs as
in step 8, in the same classes: (a) 6, (d) 7, (e) 10 (see "Disagreements"). The tools still never give opposite
verdicts.

**Coverage of the 2609 programs that Strata accepts:** the exporter 100 % (step 8: 64 %); the plugin, and so
Automizer, 64 % (step 8: 64 %). Steps 10 to 14 did not aim at more coverage in Ultimate: they moved each decision to
the tool that is responsible for it. Which constructs to support next in Ultimate is in `census.md`, step 14.

## All violations: `AutomizerBpl-Strata.epf`

**Question.** With `AutomizerBpl.epf`, Automizer stops at the first violation and reports the other checks as
`NotAnalyzedResult`. That is the TraceAbstraction default `Stop after first violation was found = true`, not a
property of the frontend. Does Automizer analyse every check of a Strata program when the option is off?

**Settings.** `AutomizerBpl-Strata.epf` in `trunk/examples/programs/regression/strata` is `AutomizerBpl.epf` plus
`Stop after first violation was found = false`. Its name starts with `AutomizerBpl`, so `StrataRegressionTestSuite`
runs every regression program with it as well.

**Run.** The 61 programs that are UNSAFE in step 14, all in the full set. `run.py --only <ids>` into two work
directories, once with `--settings AutomizerBpl.epf` and once with `--settings AutomizerBpl-Strata.epf`. Same build
(this branch after step 15, with the uncommitted lambda changes of the plugin), 60 s, 4 runs at a time, on mains power,
with 3 other Ultimate runs on the machine. `eval/all_violations.py` compares the logs; per program in
`eval/all_violations.csv`.

**Result.**

| | `AutomizerBpl.epf` | `AutomizerBpl-Strata.epf` |
|---|---|---|
| UNSAFE | 61 | 61 |
| `CounterExampleResult` | 61 | 87 |
| `NotAnalyzedResult` | 137 | 0 |
| timeouts or unknown at a check | 0 | 0 |
| run time: total / median / max | 620 s / 9.5 s / 27.2 s | 705 s / 10.3 s / 43.6 s |

- **Every check is analysed and no verdict is lost.** 19 programs get more than one counterexample, each at its
  Strata line with its Strata label. Each check that is not violated gets a `PositiveResult`.
- **With Java assertions (`-ea`), as in `StrataRegressionTestSuite`,** every UNSAFE program with more than one
  error location crashed with `AutomizerBpl-Strata.epf`: an `AssertionError` "post condition false not entailed by
  condition ..." in `FloydHoareValidityCheck.checkSafe`. Also on plain Boogie (two assertions and a postcondition
  that are violated), so the cause is in Ultimate. After the CEGAR loop, `TraceAbstractionStarter` asserts that the
  Floyd-Hoare annotation of a result is inductive *and* false at every error location. With the option off, a
  result can carry an annotation together with error locations that were reached, and there it cannot be false.
  Fix: the safety part is checked only when no error location of the result is UNSAFE; inductivity is always
  checked. The check runs only with `-ea`, so verdicts and the runs above (without `-ea`) are unaffected.
- **Run time** grows by 14 % in total. Most of it is in two loop programs with a failing `decreases`
  (`Loops.lean#5`: 9.5 s → 38.8 s; `Loops.lean#6`: 27.2 s → 43.6 s), where the loop is analysed further after the
  first violation.

**Against `strata verify`, per check.** A check matches an obligation by label, and by line when a label occurs more
than once. Two renamings are undone: Strata calls a precondition `$__callElimAssert_<label>_<n>`, and it reports both
`decreases` checks of a loop as one obligation `insertLoopInvAssert_measure_loop_<n>`.

| Automizer | `strata verify` | Checks |
|---|---|---|
| violated | ❌ fail | 70 |
| violated | ❓ unknown | 17 |
| violated | ✅ pass | **0** |
| holds | ❌ fail | 9 |

- In 43 of the 61 programs, the violated checks are exactly the obligations that Strata fails.
- **Violated where Strata says unknown (17 checks, 15 programs).** Automizer has a feasible trace where Strata cannot
  decide: 7 termination lemmas `*_terminates_0` of `rec` functions; 4 claims about uninterpreted functions under
  quantified axioms (`Cvc5FullSaturateQuant.lean#3`, `TypeAscription.lean#8` and `#9`, `Lemmas.lean#1`); 6 checks in
  loops (`decreases`, preconditions in a measure or invariant at the end of the body, an assertion in a loop body).
  This is the class "Automizer stronger" of §5.4 of `LIMITATIONS.md`, now visible per check.
- **Holds where Strata fails (9 checks, 3 programs).** Automizer assumes a check after it checked it (Boogie's
  `assert`), so a later check holds on every trace on which the earlier ones hold. Strata checks each obligation
  without the earlier ones.
  - `FailingAssertion.lean#2`: `assert x == 1; assert x == 2; assert x != 7`. The third holds after the first two.
  - `EqualitySimplification.lean#39` (5): in `Holds`, `assert [andTrue]: p && q` fails, and with `p` assumed
    `andTrueLeft`, `impliesTrueLeft` and `orFalseLeft` hold. In `Fails`, `assume !q; assert [andFalse]: p && q` fails,
    and the trace ends there, so `orFalse` and `unrelated` hold.
  - `Examples/SafeBvOps` (3): the precondition of `bv32.safeNeg(x)` excludes the minimal `x`, so the overflow checks
    of `safeSDiv` and `safeSMod` hold; the precondition `y != 0` of `safeSDiv` makes that of `safeSMod` hold.
- So with `AutomizerBpl-Strata.epf` the violated checks are the checks that fail on a trace on which all earlier
  checks hold. Each of them is a check that Strata does not pass.

## Method

**Versions.**
- Step 8: this branch at `1411f56f93` with the step-8 changes. Step 7 (before step 8): `eb0482ff0c`. In both:
  - the exporter, built from it (`trunk/source/StrataToBoogie/.lake/build/bin/strataToBoogie`);
  - the Automizer build `releaseScripts/default/UAutomizer-linux`. Its plugin jar dates from step 5; steps 6 to 8
    changed no Java code.
- Strata `f4cb73261`, the pinned revision. Strata-CLI `0534f77` for `strata verify`.
- z3 4.15.4, the one bundled with Automizer, first on `PATH` for both tools.

**Automizer.**
- `AutomizerBpl.xml` and `AutomizerBpl.epf` from `trunk/examples/programs/regression/strata`.
- Toolchain timeout 60 s (`--core.toolchain.timeout.in.seconds 60`); the process is killed at 90 s.
- 4 runs at a time, each with its own `-data` directory and config copy. With these settings Automizer stops at the
  first violation and reports the other checks as `NotAnalyzedResult`. `AutomizerBpl-Strata.epf` reports every
  violation ([All violations](#all-violations-automizerbpl-strataepf)); `run.py --settings` selects the file.
- `TIMEOUT` and `ERROR` programs were rerun with `AutomizerBpl-FPandBP.epf`. Those results are in the notes; the
  verdict columns use the default settings.

**`strata verify`.**
- `strata verify --solver z3 <file>` with default options: deductive mode, minimal check level, `--vcgen wp`, a 10 s
  solver timeout per query, and 60 s per program.
- Rerun with `--heap-api on` when Strata asks for it ("hosted heap vocabulary"): 41 programs.
- Rerun with `--vcgen symexec` when `wp` refuses a CFG body: 9 programs.
- Strata and the programs did not change in step 8, so the step-8 run reused the step-7 `strata verify` results of
  the full set (`strata.csv`, `standalone.csv`).
- Verdict per program: `all pass`, `some fail` (at least one ❌), `unknown` (no ❌, at least one ❓ or 🚨), or
  `error` (no obligation reported: a parse, type or pipeline error).

**Corpus.** 2865 distinct programs (`eval/extract.py`, `eval/run.py`).

| Set | What | Programs |
|---|---|---|
| full | `Examples/*.core.st` | 15 |
| full | `.core.st` under `StrataTest/` without the `reject/` folders: `Transform/CounterFixtures` (41 heap-API programs; normal programs that need `--heap-api on`), `Backends/CBMC` (15: one integer program, 14 string programs) | 56 |
| full | embedded in the 76 files of `StrataTest/Languages/Core/Examples/` | 339 (341 occurrences) |
| coverage | embedded in the rest of `StrataTest/` (Core `Tests`, `Transform`, `Backends`, `Pipeline`, `HeapProofs`, ...) | 2455 (2529 occurrences) |

- **Embedded program.** Either a `#strata … #end` block whose first line is `program Core;`, or a Lean string
  literal with a line that starts with `program Core;`.
  - Programs inside Lean comments are skipped. Those are mainly the expected outputs in `/-- info: … -/`, which make
    up most of the roughly 3500 `program Core;` hits that grep finds.
  - The 2 interpolated strings (`s!"…"`) are skipped.
  - Identical texts are deduplicated. A program that occurs in both sets counts for the full set.
  - Each program is identified by its file, its index in that file and its line (`file#index@line`).
- **Not included:**
  - the 16 programs in `StrataTest/Backends/CBMC/strings/tests/reject/`. They are rejections of the CBMC backend,
    not Core test programs;
  - `Examples/expected/*.core.st`, which are outputs of Strata's transforms;
  - `StrataTestExtra/` (5 `.core.st` files), which is outside `StrataTest/`.
- **Standalone check.** `strata verify --type-check` ran on every program. When the exporter answered exit 1 and
  Strata's type checker did not, the full `strata verify` was run as well. A program that Strata itself rejects is
  "not standalone": ill-typed on purpose, missing context, or failing Strata's termination check.
- **Cross-check against `#guard_msgs`.**
  - 216 full-set programs are bound by `def NAME := #strata …`, and their file has a `#guard_msgs` block for an
    `#eval …verify… NAME`. That block was summarised the same way as the `strata verify` output.
  - 210 of the 216 agree with this run.
  - 5 differ because of the solver: `Set.lean` #4, #6, #13, #25 and #26 pass in the Lean test, which uses cvc5, and
    are `unknown` with z3. The exporter rejects all 5 anyway (sets).
  - 1 is an artefact of the extractor: it matched a block that is not this program's output
    (`VerdictNamedConstructors`).
- **Obligation level.** Per program, a verdict pair was recorded, and for each obligation where the outputs allow:
  - a SAFE program proves all its checks;
  - for an UNSAFE program, the failing check was compared with the obligations that Strata fails;
  - Automizer does not analyse the checks after the first violation. The comparison of every check is in
    [All violations](#all-violations-automizerbpl-strataepf).

**Reproduce.**

```
docs/strata-frontend/eval/run.sh trunk/source/StrataToBoogie/.lake/build/bin/strataToBoogie \
    releaseScripts/default/UAutomizer-linux <Strata-CLI>/.lake/build/bin/strata <Strata> <work>
python3 docs/strata-frontend/eval/rec_probe.py <exporter> <work>          # rec question
python3 docs/strata-frontend/eval/rec_axiom.py --old-exporter … --work <work>   # rec question, commit 92ce61a1e3
python3 docs/strata-frontend/eval/rec_ground.py --automizer … --strata … --exporter … --regdir … --work <work>
                                                                             # step 8: rec programs in both sets
python3 docs/strata-frontend/eval/analyze.py <work> [docs/strata-frontend/eval/results.csv]
# all violations: <ids> = the UNSAFE programs of results.csv; the same run.sh arguments, two work directories
docs/strata-frontend/eval/run.sh … <work-default> --only <ids>
docs/strata-frontend/eval/run.sh … <work-strata> --only <ids> --settings AutomizerBpl-Strata.epf
python3 docs/strata-frontend/eval/all_violations.py <work-default> <work-strata> docs/strata-frontend/eval/all_violations.csv
```

Files in `eval/`:

| File | What |
|---|---|
| `extract.py` | the extractor |
| `run.sh`, `run.py` | the driver |
| `rec_stub.py`, `rec_probe.py`, `rec_axiom.py` | the `rec` question |
| `rec_ground.py` | step 8: Automizer and `strata verify` on every `rec` program that the exporter exports, also in the coverage set |
| `analyze.py` | the classification, including the hand-classified disagreements, and the tables below |
| `results.csv` | one row per program: exporter, Strata type check, Automizer, `strata verify`, `#guard_msgs`, class and note |
| `rec.csv`, `rec_axiom.csv` | raw data for question 1 |
| `rec_ground.csv` | raw data for question 1, step 8 |
| `all_violations.py`, `all_violations.csv` | all violations: `AutomizerBpl.epf` against `AutomizerBpl-Strata.epf`, and each violated check against `strata verify` |

- `run.sh` took about 45 min in step 7 (Automizer: 410 runs, 2123 s of run time in total); in step 8, without
  `strata verify`, 15 min (3428 s of Automizer run time, 4 runs at a time, with other jobs on the machine).
- The exporter needs a median of 0.1 s per program. In step 7 at most 1.1 s; in step 8 at most 8.6 s under load, and
  the slowest programs take 0.1-0.3 s when run alone. Evaluating ground `rec` applications is bounded by 1,000,000
  steps (`fib(20)` takes 0.09 s; `fib(25)` is rejected after 0.2 s).
- `strata verify` needs at most 6.2 s per program.

## Summary

**Full set (410 programs).**

| Outcome | Programs | Before step 8 |
|---|---|---|
| exported | 213 | 205 |
| rejected as unsupported (exit 4) | 129 | 137 |
| heap API: needs `--heap-api on`; exit 4 since step 8, a type error (exit 1) before | 35 | 35 |
| not standalone: Strata rejects it too | 33 | 33 |

- 9 programs are newly exported, all with `rec` functions: 2 that were rejected for the `rec` function itself and 7
  that were rejected for the rank hypotheses of their termination lemmas (datatype witness rule).
- 1 is newly rejected by the stricter datatype rule: `RemoveIrrelevantDatatypes.lean#4` (SAFE / all pass before).

Results for the 213 exported programs:

| Automizer \ `strata verify` | all pass | some fail | unknown | Total |
|---|---|---|---|---|
| SAFE | **141** | 0 | 4 | 145 |
| UNSAFE | 0 | **49** | 12 | 61 |
| TIMEOUT | 5 | 0 | 0 | 5 |
| ERROR | 1 | 1 | 0 | 2 |

- **Agreement: 190 of 213 (89 %)**; before step 8, 186 of 205 (91 %).
  - In the 141 SAFE/all-pass programs, Strata proves 344 obligations and Automizer reports 345 checks that hold.
  - In all 49 UNSAFE/some-fail programs, the check that Automizer reports violated is one that Strata fails, with
    the same label.
- **The tools never decide the same program differently**: no SAFE against fail, no UNSAFE against all pass. This
  also holds for the 71 coverage-set programs with `rec` functions that step 8 exports (question 1).
- No exported program changed its Automizer verdict in step 8.
- **The 23 differences** (before step 8: 19):

  | Class | Count | What it means |
  |---|---|---|
  | (a) by design | 6 | |
  | (b) known gap | 0 | |
  | (c) bug | 0 | |
  | (d) Ultimate weakness | 7 | Strata decides, Automizer times out or fails |
  | (e) Strata weakness | 10 (6) | Automizer decides correctly where Strata reports `unknown`; the 4 new ones are termination lemmas of `rec` functions that do not terminate |

  Automizer decides 16 programs that Strata leaves `unknown` (before: 12), and Strata decides 7 that Automizer
  does not.

**Coverage set (2455 programs).**
- 1447 exported (59 %; before step 8, 1376), 777 unsupported (847), 223 not standalone, 8 heap API.
- 71 programs are newly exported, all with `rec` functions, and 1 is newly rejected
  (`CounterexampleAxiomGateTest.lean#7`, the stricter datatype rule).
- The parse/type error on a program that Strata accepts (finding 2 below) is fixed: it is exported.
- No internal error (exit 3) and no crash.

**Both sets (2865 programs).**
- 1660 exported (before step 8: 1581), 906 unsupported (984), 256 not standalone, 43 heap API, 0 parse/type
  errors on programs that Strata accepts (1).
- Without the not-standalone programs, the exporter accepts **1660 of 2609 (64 %)**; before step 8, 1581 (61 %).

### First unsupported feature (exit 4)

The exporter reports the first unsupported construct it meets. Question 1 measures how many programs `rec` alone
blocks. A program moves to another row when step 8 lifts the construct that came first. Of the programs rejected
before step 8 for `rec` (80) or for a datatype quantifier (89), 80 are exported, 44 are rejected for an application
of a `rec` function to non-ground arguments, 3 because the evaluator does not reach a ground value, 2 for a `rec`
function without parameters, and 34 meet a construct that came later: 18 a lambda or function-typed value (often
Strata's abstraction of a call in a termination lemma, a variable `f_fn` of function type), 6 an axiom after a
generated lemma, 5 strings, 5 `cover`. 6 stay rejected for a datatype quantifier.

| Feature | Full | Coverage | Total | Before step 8 |
|---|---|---|---|---|
| strings, regular expressions | 23 | 166 | 189 | 184 |
| lambdas, function-typed values | 12 | 155 | 167 | 149 |
| sequences | 22 | 97 | 119 | 119 |
| `cover` | 17 | 78 | 95 | 90 |
| datatype with type parameters | 5 | 70 | 75 | 75 |
| polymorphic procedure | 1 | 69 | 70 | 70 |
| `rec` function applied to arguments that are not ground | 2 | 42 | 44 | (`rec` function: 80) |
| polymorphic function with generated lemmas (polymorphic `rec`, or partial operators in the body) | 4 | 32 | 36 | 36 |
| axiom or `distinct` after the first procedure or lemma | 5 | 24 | 29 | 23 |
| sets | 24 | 2 | 26 | 26 |
| polymorphic lemma | 1 | 18 | 19 | 19 |
| type with parameters | 7 | 11 | 18 | 18 |
| datatype quantifier that needs a witness | 3 | 5 | 8 | 89 (83 from termination lemmas) |
| top-level block command | 1 | 3 | 4 | 4 |
| `rec` function: value at ground arguments not computed | 1 | 2 | 3 | |
| `rec` function without parameters | 0 | 2 | 2 | |
| map operation (`update` on a constant map) | 1 | 0 | 1 | 1 |
| bit-vector conversion | 0 | 1 | 1 | 1 |
| **total** | **129** | **777** | **906** | **984** |

The heap API is not in this table: the 43 heap-API programs are counted separately above, as before step 8.

## Disagreements

Every disagreement below was classified by reading the program and Automizer's counterexample. Program text, logs
and counterexamples are in the work directory; `eval/results.csv` has the per-program data.

### (a) By design: execution semantics against modular semantics (6)

| Program | Automizer | `strata verify` | Why |
|---|---|---|---|
| `FreeRequireEnsure.lean#1` | SAFE | `g_eq_15_internal` unknown | The call enters `Proc`'s body, which gives `g = 16`. That contradicts `free ensures g < 10`, so the path ends and the assert after the call is unreachable. Strata uses only the contract. |
| `Map.lean#2` | SAFE | `ext` unknown | Ultimate's maps are extensional (the documented difference); Strata's are not without `--use-array-theory`. |
| `EqualitySimplification.lean#54` | UNSAFE `stale` | unknown | The loop has no invariant. Automizer iterates it, and `x == 2` in the first iteration is a real violation. Strata cuts the loop, havocs `x`, and cannot confirm the model. |
| `Loops.lean#1` | UNSAFE `measure_decrease` | unknown | `decreases n`, which the source marks `// WRONG`, does not decrease. Strata reports the check of the cut loop as unknown ("pass on 1 path, unknown on 1 path"). |
| `Loops.lean#6` | UNSAFE `loop_measure_end_calls_Int.SafeDiv_0` | unknown | `k` reaches 0 after the first iteration, so the measure `i / k` divides by zero. This is the comment's intent. Strata havocs `k` at the cut. |
| `Loops.lean#7` | UNSAFE `loop_invariant_end_calls_Int.SafeDiv_0` | unknown | At loop exit `i == n`, so the invariant `1 / (n - i)` divides by zero. Strata cannot confirm the model of the cut loop. |

In the four UNSAFE cases, Strata has a counterexample but its model validation demotes it to `unknown`, because a
cut loop makes the model possibly spurious. Automizer's traces are real executions.

### (b) Known documented gaps (0)

- The datatype witness gap of step 6 (`dt_assume_vacuous`) is closed by the stricter rule; see the datatype
  question below. Before step 8 no exported program hit it.
- `rec` functions: an application whose value the exporter does not state is rejected, so they produce no
  disagreement.

### (c) Bugs in exporter or plugin (0)

No exported program gives a wrong verdict. Two findings that concern rejections and not verdicts are under "Bugs and
findings".

### (d) Ultimate weaknesses (7)

| Program | Automizer | `strata verify` | Cause |
|---|---|---|---|
| `Examples/TwoLoops` | TIMEOUT | all pass | default settings; **SAFE with FPandBP** |
| `Loops.lean#2` (Gauss sum) | TIMEOUT | all pass | nonlinear invariant; **SAFE with FPandBP** (study §5.4) |
| `Loops.lean#3` | TIMEOUT | all pass | nonlinear invariants; **SAFE with FPandBP** |
| `Examples/IrrelevantAxioms` | TIMEOUT | all pass | quantified axioms over uninterpreted functions (`f` monotone, `g(g(x)) == g(x)`, ...). z3 builds no model, as for `rec` and datatype axioms. Also a timeout with FPandBP |
| `Axioms.lean#1` | TIMEOUT | all pass | axiom `forall y :: f(y) > y`; the timeout is already in IcfgBuilder. Also a timeout with FPandBP |
| `EqualitySimplification.lean#21` | ERROR | all pass | `UnsupportedOperationException: support for alternating quantifiers not yet implemented`, from `assume forall y :: g(y); assume exists y :: !g(y)`. Same with FPandBP |
| `EqualitySimplification.lean#29` | ERROR | some fail | same exception |

### (e) Strata weaknesses (10; 6 before step 8)

In each case Automizer's verdict was checked by hand. In each case z3, as Strata calls it, does not decide the
quantified axiom, or Strata cannot confirm the model.

| Program | Automizer | `strata verify` | Check by hand |
|---|---|---|---|
| `Cvc5FullSaturateQuant.lean#1` | SAFE | `p7` unknown | `p(7)` follows from `forall x :: {p(x+1)} x > 5 ==> p(x+1)` at `x = 6`. z3 does not instantiate the trigger; the Lean test needs cvc5 with `--full-saturate-quant` |
| `Cvc5FullSaturateQuant.lean#2` | SAFE | `p7` unknown | as above, with `p(Validity)` and `Validity == 7` |
| `Cvc5FullSaturateQuant.lean#3` | UNSAFE `q5` | unknown | `q(5)` does not follow: the axiom needs `x > 5` |
| `Lemmas.lean#1` | UNSAFE `f_big` | unknown | `f(0) > 1` is false: `f = 1` satisfies `f(x) > 0` |
| `TypeAscription.lean#8` | UNSAFE `wrong` | unknown | `f(3) == 4` is false under `forall x :: f(x) == x` |
| `TypeAscription.lean#9` | UNSAFE `wrong` | unknown | as above, without ascriptions |
| `AbstractedLemmas.lean#1` | UNSAFE `loop_terminates_0` | unknown | `loop(xs)` calls `loop(xs)`: no termination; `adtRank(xs) < adtRank(xs)` is false for every `xs = Cons(…)` |
| `AbstractedLemmas.lean#5` | UNSAFE `f_terminates_0` | unknown | `f(Nil)` calls `f(Nil)`; `0 < adtRank(Nil)` does not follow from the rank axioms |
| `AbstractedLemmas.lean#6` | UNSAFE `g_terminates_0` | unknown | `f(Nil)` calls `g(Nil)`, which calls `f(Nil)` |
| `AbstractedLemmas.lean#15` | UNSAFE `f_terminates_0` | unknown | `f(t, k)` calls `f(t, k)` for a `Leaf` |

The four new cases are the programs that the Lean file names `nonTerminatingPgm`, `rankZeroSelfCallPgm`,
`rankZeroMutualCallPgm` and `mixedBoundGuardElsePgm`; its `#guard_msgs` expect `unknown` too.

## Question 1: `rec` functions

**Method.** `eval/rec_probe.py` checks each of the 267 programs that contain `rec function`.
- Every `rec` block was replaced by bodyless declarations of its functions (`eval/rec_stub.py`), and the program was
  exported again.
- If the stub exports, the program is rejected only because of its `rec` functions. That includes Strata's
  termination and well-formedness lemmas for those functions.

**Rejected only because of `rec`: 164 programs (18 full, 146 coverage).**
- In 73 of them the first diagnostic names the `rec` function.
- In 91 it names something that Strata generates for it:
  - 74: a datatype quantifier that needs a witness. Strata's termination lemma of a structural `rec` function
    assumes rank axioms under an implication, `(forall x :: adtRank(x) >= 0) ==> … ==> adtRank(tl) < adtRank(xs)`,
    which the step-6 rule rejects;
  - 9: a polymorphic termination lemma;
  - 8: a lambda in a well-formedness lemma.
- The other 103 programs with `rec` would stay rejected: 34 for another construct or a type error Strata also reports,
  67 for another unsupported construct (parametric datatypes, lambdas, strings, `cover`), and 2 that the probe could
  not stub, which have parametric datatypes anyway.

**The 164 programs by kind:**

| Measure | Uses of the function outside its definition | Programs |
|---|---|---|
| int (`decreases`) / structural (`@[cases]`) | none: only Strata's termination and well-formedness checks matter | 41 / 43 = **84** |
| | only ground arguments (literals, constructor terms), e.g. `fib(14)` | 16 / 18 = **34** |
| | symbolic arguments (`r == fib(n)`, `forall`) | 25 / 21 = **46** |

How the uses were counted: a regex over the program without its `rec` blocks (`rec_probe.py`, column `ground`).

**Step-4 axiom encoding, measured.** `eval/rec_axiom.py` ran the exporter built from `92ce61a1e3` on the 164
programs. Automizer ran on the `.bpl` it produced, with the same settings and 60 s timeout.

| | Programs |
|---|---|
| rejected by that exporter | 104: 83 with datatypes, which it did not support (82 structural), 9 polymorphic, 7 with lambdas in a well-formedness lemma, 3 by the axiom scope rule (a generated lemma before an axiom), 2 `rec` functions without parameters |
| exported | 60, all with int measures |
| … decided within 60 s | **23**, all agreeing with `strata verify` (7 SAFE, 16 UNSAFE). 22 of them have no use of the function: the verdict comes from the termination lemmas, and the defining axiom plays no part |
| … TIMEOUT | **37**, median run time 65 s. 26 of the 27 exported programs that apply the function time out; the 27th is decided by its failing termination check |

So the axiom encoding handles no program whose verdict depends on the definition. This confirms the step-4
measurement on the corpus.

**Bounded unrolling** was not built. It decides by construction:
- the 84 programs without uses, where no unrolling is needed;
- the 34 with only ground uses, which unroll to a value. `fib(14)` needs about 1000 unfoldings: the exporter would
  evaluate it, not leave it to z3.

That makes 118 of 164 (72 %). The 46 with symbolic uses need induction, which neither encoding has. Unrolling to a
fixed depth gives the false UNSAFE that step 4 saw.

**Recommendation: support `rec` functions in the step-6 style, as ground facts.**
1. Declare the function as uninterpreted.
2. Keep Strata's termination and well-formedness lemmas as `lemma$` procedures. For structural measures, map
   `adtRank` to the exporter's `$size` function, whose ground facts (`size(C(…a…)) > size(a)`) already prove the
   rank hypotheses. That removes the 74 datatype-witness rejections.
3. For every application the program mentions with ground arguments, assume its value, which the exporter computes
   with Strata's evaluator.
4. Reject an application with symbolic arguments in a checked position. An uninterpreted function proves only what
   holds for every function, so SAFE stays sound, but a counterexample could be false.

This handles up to 118 of the 164 programs (15 of them in the full set) with no quantified axiom. The other 9
polymorphic and 8 lambda cases still need monomorphized lemmas and lambda lifting. The defining axiom should not
come back: in this corpus it never decided a program that needed it.

### Step 8: the recommendation, implemented

Step 8 implements the recommendation (the exporter's README, "Step 8: `rec` functions"):
- each function of a `rec` block is declared without a body or axiom;
- Strata's termination and well-formedness lemmas become `lemma$` procedures. In a structural termination lemma the
  exporter drops the rank hypotheses and writes `D..adtRank` as `D$size`;
- for each application to closed arguments, Strata's evaluator (`LExpr.evalCounted`, at most 1,000,000 steps and
  20,000 nested calls) computes the value, and `axiom f(c̄) == v;` states it. No axiom is written where the
  precondition is false;
- any other application is rejected, and so is a ground one whose value the evaluator does not reach.

**The 164 programs that only `rec` blocked** (`eval/rec_ground.py`, `rec_ground.csv`):

| | No uses | Only ground uses | Symbolic uses | Total |
|---|---|---|---|---|
| exported | **65** | **15** | 0 | **80** (9 full, 71 coverage) |
| rejected: application to non-ground arguments | 1 | 1 | 42 | 44 |
| rejected: the evaluator does not reach the value (a function that does not terminate; a violated precondition inside) | 0 | 3 | 0 | 3 |
| rejected: lambda or function-typed value in a generated lemma (`f_fn`) | 12 | 8 | 2 | 22 |
| rejected: polymorphic lemma, or `rec` function without parameters | 6 | 3 | 2 | 11 |
| rejected: axiom or `distinct` after a generated lemma | 0 | 4 | 0 | 4 |

The 1 "no use" and 1 "only ground" program with a non-ground application apply a `rec` function in another `rec`
function's `requires` or `decreases`, which the regex of `rec_probe.py` does not count as a use.

All 267 programs with `rec`: 80 exported (before step 8: 0).

**Verdicts of the 80 exported programs** (Automizer with the default settings, `strata verify` as above):

| Automizer \ `strata verify` | all pass | some fail | unknown |
|---|---|---|---|
| SAFE | **40** | 0 | 1 |
| UNSAFE | 0 | **28** | 11 |

- No TIMEOUT: Automizer needs at most 16.9 s (median 12.2 s, with 4 runs in parallel and other jobs on the
  machine). The axiom encoding of step 4 timed out on 37 of its 60.
- In all 28 UNSAFE/some-fail programs, Automizer's violated check is one that Strata fails.
- **No opposite verdicts.** Each of the 12 other programs was checked by hand:
  - 9 UNSAFE at a termination lemma of a function that does not terminate: `bad(xs)` calls `bad(xs)` or
    `bad(Cons(1, xs))`, `f(Nil)` calls `f(Nil)`, `badList(xs)` calls `badTree(Node(xs))`, which calls
    `badList(xs)`, `bad(g(xs))` with `g` the identity, and `(fun ignored => 0)(bad(xs))`. The lemma is false; Strata
    reports `unknown` (it cannot confirm the model). Strata's tests expect that (`TerminationCheckTests`,
    `AbstractedLemmas`). Class (e).
  - `RecursivePreconditionTests.lean#1`: UNSAFE `f_goal`; `ensures x == 7` with `x` a free parameter is false. The
    callee's `free ensures` mentions `bad2(Nil())`, whose precondition `false` fails, so no value is stated. Class (e).
  - `CFGCounterexampleGatingTest.lean#11`: UNSAFE `ybig`; the loop leaves with `y == 3`, so `y > 3` fails. Strata
    cuts the loop. Class (a).
  - `CounterexampleWorkBudgetTest.lean#29`: SAFE where Strata says `unknown`. `H`'s body sets `r := 20`, which
    contradicts its `free ensures r < 10`, so the path ends at the call (as `FreeRequireEnsure.lean#1`). Class (a).
- `strata verify` itself fails true claims about `rec` functions in constant values, quantifier bodies and function
  bodies (it unfolds only the ground calls in procedure statements); the golden test `RecGround` shows three. The
  corpus has none of these.

Compared with the step-7 estimate (118 of 164): the 84 programs without uses and the 34 with ground uses are
handled, except where a generated lemma has a lambda or function-typed variable, is polymorphic, or comes before an
axiom (37), or where the value is not computed (3). Those were hidden behind the datatype-witness rejection of the
rank hypotheses.

## Question 2: the datatype assumption gap (`dt_assume_vacuous`)

**Question.** How many exported programs have a `forall` (or a negated `exists`) over a datatype-typed variable in a
position the exporter assumes? These would be lost if that case were rejected too.

**Method.**
- Datatype type names are the types with a `T$tag` function in the generated `.bpl`, so type synonyms are resolved.
- Every `(forall v: T ::` and `(exists v: T ::` with `T` a datatype was located in each `.bpl` and classified by the
  statement or declaration it occurs in: `assume`, `axiom`, `requires`, `free requires`, `ensures`, `assert`,
  invariant. Lines that the exporter generates (`datatypeFacts`) contain no such quantifier.
- Cross-check: a grep over the Strata source of the exported programs, for `assume`, `axiom`, `requires` or `free`
  lines with a quantifier. It found the same single-line case; the other case spans lines.

**Result.**
- 92 of the 1581 exported programs (45 in the full set) declare a datatype.
- 11 have a datatype quantifier at all. 26 of these quantifiers are in an `assert` (proved `forall`, which is
  accepted), and **2 are in an `axiom`**:
  - `RemoveIrrelevantDatatypes.lean#4` (full set): `axiom p(1) == (forall x: AxOnly :: …)`. The quantifier is
    under `==`, so it has both polarities; it is a tautology.
    Automizer SAFE, Strata all pass.
  - `CounterexampleAxiomGateTest.lean#7` (coverage): `axiom forall b : Box :: weight(b) >= 0`, a positive `forall`.
- No exported program has such a quantifier in `assume`, `requires`, a free clause, or under a negated `exists`.

**Answer.** A stricter rule would lose **2 programs** (1 in the full set, 1 in the coverage set), 0.13 % of the
exported programs. It would also change 3 regression files of step 6: `dt_assume_vacuous`, `dt_claims` (`assume
forall l :: p(l)`) and `dt_quant_allowed` (`assume forall k :: …`; its `assume exists` stays allowed).

**Recommendation.** Adopt the stricter rule (reject a positive datatype `forall`, or negative `exists`, in an assumed
position), since it costs almost nothing on Strata's corpus and closes the last known false UNSAFE. The one
alternative worth keeping in mind is to accept such an axiom when it is closed and has no free program variables, as
in both programs, and to warn instead. That is more work for 2 programs.

### Step 8: the stricter rule, implemented

Step 8 adopts the stricter rule, with roles: a datatype quantifier is rejected where it has existential force in a
proved position, and where it has universal force in an assumed position (the exporter's README, "Quantifiers that
need a witness"). Measured with the step-8 exporter:
- Exactly the **2 programs** predicted above are lost: `RemoveIrrelevantDatatypes.lean#4` and
  `CounterexampleAxiomGateTest.lean#7`, both "`forall` over … in an axiom".
- The 3 regression files changed: `dt_assume_vacuous` became the golden rejection `RejectDatatypeAssumeVacuous`;
  `dt_claims` and `dt_quant_allowed` lost their assumed `forall`s (golden rejections `RejectDatatypeForallAxiom`,
  `RejectDatatypeForallRequires`, ...).
- 8 programs are rejected for a datatype quantifier in step 8 (before: 89). The 83 rejections of rank hypotheses in
  termination lemmas are gone, because the exporter drops those hypotheses.

## Bugs and findings

**No wrong verdicts.** No exporter crash or internal error (0 of 2865), no Boogie parse error on an exported
program, and no plugin error, in step 7 and in step 8. Step 7 made no fixes; step 8 fixed findings 1 and 2.

1. **Heap-API programs are reported as type errors.** This affects 43 programs, among them all 41
   `CounterFixtures`.
   - Without `--heap-api on`, Strata's type checker rejects `Heap`, `Ref`, `Field` and `Locs` with "… is hosted
     heap vocabulary: declare it, or verify with --heap-api on". The exporter passes this through as a `type` error
     (exit 1).
   - The exporter has no such option, so the advice cannot be followed.
   - Suggestion: report these as `unsupported: heap API` (exit 4). Behaviour does not change; only the
     classification and the message do.
   - Reproducer: `StrataTest/Transform/CounterFixtures/Account.core.st`.
   - **Fixed in step 8.** When Strata's type check fails, the exporter asks Strata's own
     `Core.Heap.Hosting.withHostedHint` whether the error names hosted heap vocabulary; if so it reports
     "unsupported: the heap API (`Field` is Strata's hosted heap vocabulary, which `strata verify --heap-api on`
     provides; Strata's type error without it: …)", exit 4, with the range of the type error. 56 programs get
     it: the 43 that Strata verifies with `--heap-api on`, and 13 that Strata rejects also then. Golden test
     `RejectHeapApi`.
2. **A CFG `loopInvariant` given as a string on an unreachable block** is rejected with exit 1:
   "procedure 'P': block 'dead' has a `loopInvariant`; run `cfgLoopElim` before precondition elimination".
   - `strata verify --vcgen symexec` drops the annotation and passes `y0`. This is
     `StrataTest/Transform/CFGLoopElimTest.lean#15`, a deliberate edge case.
   - The same annotation on a reachable block is a Strata error too (`#14`), so only this one case differs.
   - Reproducer:

     ```
     program Core;
     procedure P(out y : int)
     spec { ensures [y0]: (y == 0); }
     cfg entry {
       entry: { y := 0; goto done; }
       @[loopInvariant = "y >= 0"]
       dead: { goto done; }
       done: { return; }
     };
     ```

   - Suggestion: `hoistCfgInvariants` could drop a non-expression `loopInvariant` on an unreachable block, as
     `cfgLoopElim` does, or report it as `unsupported`. Not fixed: it is a rejection, not a wrong translation.
   - **Fixed in step 8.** As `cfgLoopElim` does, the exporter drops the `loopInvariant` annotations of blocks that
     the entry does not reach, before it reads the others. That is sound: no execution reaches the block, so its
     invariant is never checked or assumed. `#15` is exported (SAFE in Automizer, as in Strata); `#14`, with the
     annotation on a reachable block, is still Strata's error. Golden tests `CfgDeadInvariant`,
     `RejectCfgStringInvariant`.
3. **Ultimate (not the frontend): alternating quantifiers** in assumptions throw
   `UnsupportedOperationException`. Reproducer, `EqualitySimplification.lean#21`:

   ```
   program Core;
   function g (y : int) : bool;
   procedure U() {
     assume forall y : int :: g(y);
     assume exists y : int :: !g(y);
     assert [undetectedQuant]: exists y : int :: int.lt(1, 0) && g(y);
   };
   ```

4. **The source map of commit `92ce61a1e3` is unreadable by today's plugin** ("Malformed source map"). This matters
   only for re-measuring that commit; `rec_axiom.py` therefore runs Automizer on its `.bpl` directly.

## Full-comparison table

The columns:
- Automizer: verdict, and for UNSAFE the reported check and its Strata line.
- `strata verify`: verdict and counts. `all pass (n)`; `some fail (k of n)`; `unknown (k of n)`, where k are the ❓
  obligations. Extra flags in brackets.
- Class: `agree`, (a)-(e), `rejected: <first unsupported feature>`, `heap API`, or `not standalone` (Strata rejects
  it as well).

Sources: `Core/Examples/` stands for `StrataTest/Languages/Core/Examples/`, and `#i@l` is the i-th program of the
file, starting on line l.


| # | Source | Automizer | strata verify | Class | Note |
|---|---|---|---|---|---|
| 1 | `Examples/AxiomRelevancePaths.core.st` | SAFE | all pass (3) | agree |  |
| 2 | `Examples/CFGLoopFree.core.st` | SAFE | all pass (7) [--vcgen symexec] | agree |  |
| 3 | `Examples/CFGNondet.core.st` | SAFE | all pass (1) [--vcgen symexec] | agree |  |
| 4 | `Examples/CFGSimple.core.st` | SAFE | all pass (6) [--vcgen symexec] | agree |  |
| 5 | `Examples/CSEPathSplits.core.st` | SAFE | all pass (11) | agree |  |
| 6 | `Examples/DoubleTwice.core.st` | SAFE | all pass (2) | agree |  |
| 7 | `Examples/HeapReasoning.core.st` | rejected | all pass (50) | rejected: strings, regex |  |
| 8 | `Examples/IrrelevantAxioms.core.st` | TIMEOUT | all pass (1) | (d) | quantified axioms over uninterpreted functions: z3 finds no model; timeout also with FPandBP |
| 9 | `Examples/LoopSimple.core.st` | SAFE | all pass (5) | agree |  |
| 10 | `Examples/ProcedureTypeError.core.st` | rejected (parse/type error) | error | not standalone | Strata rejects it: ProcedureTypeError.core.st(21, (4-38)) ❌ Type checking error. Procedure 'SumPositive', con |
| 11 | `Examples/SafeBvOps.core.st` | UNSAFE (check set_a_calls_Bv32.SafeAdd_0, line 11) | some fail (8 of 8) | agree |  |
| 12 | `Examples/SarifTest.core.st` | SAFE | all pass (2) | agree |  |
| 13 | `Examples/SimpleProc.core.st` | SAFE | all pass (2) | agree |  |
| 14 | `Examples/TwoLoops.core.st` | TIMEOUT | all pass (2) | (d) | timeout with the default settings; SAFE with FPandBP |
| 15 | `Examples/TypeError.core.st` | rejected (parse/type error) | error | not standalone | Strata rejects it: TypeError.core.st(23, (2-18)) ❌ Type checking error. Procedure 'TestLambdaTypeCheck': [cal |
| 16 | `StrataTest/Backends/CBMC/SimpleAdd/simpleAdd.core.st` | SAFE | all pass (1) | agree |  |
| 17 | `StrataTest/Backends/CBMC/strings/tests/axiom_outside_unreached.core.st` | rejected | unknown (1 of 2) | rejected: strings, regex |  |
| 18 | `StrataTest/Backends/CBMC/strings/tests/axiom_unreached.core.st` | rejected | unknown (1 of 2) | rejected: strings, regex |  |
| 19 | `StrataTest/Backends/CBMC/strings/tests/coretogoto_assign.core.st` | rejected | some fail (2 of 3) | rejected: strings, regex |  |
| 20 | `StrataTest/Backends/CBMC/strings/tests/internal_diagnostic_spoof.core.st` | rejected | some fail (1 of 1) | rejected: lambdas, function-typed values |  |
| 21 | `StrataTest/Backends/CBMC/strings/tests/invalid_unresolved_exit.core.st` | rejected (parse/type error) | error | not standalone | Strata rejects it: invalid_unresolved_exit.core.st(3, (2-15)) ❌ Type checking error. Procedure 'main': #[<[pr |
| 22 | `StrataTest/Backends/CBMC/strings/tests/loop_decreases_string.core.st` | rejected | some fail (1 of 4) | rejected: strings, regex |  |
| 23 | `StrataTest/Backends/CBMC/strings/tests/ops_assert.core.st` | rejected | some fail (17 of 34) | rejected: strings, regex |  |
| 24 | `StrataTest/Backends/CBMC/strings/tests/ops_assign.core.st` | rejected | some fail (7 of 13) | rejected: strings, regex |  |
| 25 | `StrataTest/Backends/CBMC/strings/tests/ops_assume_branch.core.st` | rejected | some fail (2 of 4) | rejected: strings, regex |  |
| 26 | `StrataTest/Backends/CBMC/strings/tests/ops_at_symbolic.core.st` | rejected | some fail (2 of 4) | rejected: strings, regex |  |
| 27 | `StrataTest/Backends/CBMC/strings/tests/ops_symbolic.core.st` | rejected | some fail (4 of 7) | rejected: strings, regex |  |
| 28 | `StrataTest/Backends/CBMC/strings/tests/string_function.core.st` | rejected | some fail (3 of 5) | rejected: strings, regex |  |
| 29 | `StrataTest/Backends/CBMC/strings/tests/string_loop.core.st` | rejected | some fail (1 of 5) | rejected: strings, regex |  |
| 30 | `StrataTest/Backends/CBMC/strings/tests/string_tmp_collision.core.st` | rejected | some fail (3 of 6) | rejected: strings, regex |  |
| 31 | `Core/Examples/AbstractedLemmas.lean#1@30` | UNSAFE (lemma loop_terminates_0, line 5) | unknown (1 of 1) | (e) | loop(xs) calls loop(xs): does not terminate; the lemma is false for xs = Cons(..), Strata cannot confirm the model |
| 32 | `Core/Examples/AbstractedLemmas.lean#2@55` | rejected | some fail (1 of 4) | rejected: lambdas, function-typed values |  |
| 33 | `Core/Examples/AbstractedLemmas.lean#3@92` | SAFE | all pass (3) | agree |  |
| 34 | `Core/Examples/AbstractedLemmas.lean#4@127` | rejected | some fail (1 of 2) | rejected: lambdas, function-typed values |  |
| 35 | `Core/Examples/AbstractedLemmas.lean#5@158` | UNSAFE (lemma f_terminates_0, line 5) | unknown (1 of 1) | (e) | f(Nil) calls f(Nil): does not terminate; adtRank(Nil) = 0 refutes 0 < adtRank(xs); Strata cannot confirm the model |
| 36 | `Core/Examples/AbstractedLemmas.lean#6@182` | UNSAFE (lemma g_terminates_0, line 5) | unknown (2 of 2) | (e) | f(Nil) calls g(Nil) calls f(Nil): does not terminate; Strata cannot confirm the model |
| 37 | `Core/Examples/AbstractedLemmas.lean#7@218` | rejected (parse/type error) | error | not standalone | Strata rejects it: 46ef5622ef.core.st((5, 0)-(8, 2)) termination checking 'f': decreasing argument contains a |
| 38 | `Core/Examples/AbstractedLemmas.lean#8@241` | rejected (parse/type error) | error | not standalone | Strata rejects it: 5577504653.core.st((5, 0)-(8, 2)) termination checking 'f': decreasing argument contains a |
| 39 | `Core/Examples/AbstractedLemmas.lean#9@262` | rejected (parse/type error) | error | not standalone | Strata rejects it: 41252cbe49.core.st((5, 0)-(8, 2)) termination checking 'f': decreasing argument contains a |
| 40 | `Core/Examples/AbstractedLemmas.lean#10@282` | rejected (parse/type error) | error | not standalone | Strata rejects it: 3eb910b030.core.st((5, 0)-(8, 2)) termination checking 'f': decreasing argument contains a |
| 41 | `Core/Examples/AbstractedLemmas.lean#11@302` | rejected (parse/type error) | error | not standalone | Strata rejects it: de8bf1e166.core.st(4, (0-50)) ❌ Type checking error. Error in constructor Wrap: Datatype T |
| 42 | `Core/Examples/AbstractedLemmas.lean#12@328` | UNSAFE (check f_body_calls_Tree..l_0, line 5) | some fail (1 of 2) | agree |  |
| 43 | `Core/Examples/AbstractedLemmas.lean#13@359` | rejected | unknown (1 of 2) | rejected: rec function: value at ground arguments not computed |  |
| 44 | `Core/Examples/AbstractedLemmas.lean#14@393` | SAFE | all pass (2) | agree |  |
| 45 | `Core/Examples/AbstractedLemmas.lean#15@423` | UNSAFE (lemma f_terminates_0, line 5) | unknown (1 of 1) | (e) | f(t, k) calls f(t, k) on a Leaf: does not terminate; Strata cannot confirm the model |
| 46 | `Core/Examples/AbstractedLemmas.lean#16@448` | UNSAFE (check f_body_calls_Tree..l_0, line 5) | some fail (1 of 2) | agree |  |
| 47 | `Core/Examples/AbstractedLemmas.lean#17@475` | SAFE | all pass (2) | agree |  |
| 48 | `Core/Examples/AbstractedLemmas.lean#18@509` | rejected | some fail (1 of 8) | rejected: polymorphic function with generated lemmas |  |
| 49 | `Core/Examples/AbstractedLemmas.lean#19@571` | rejected | all pass (4) | rejected: lambdas, function-typed values |  |
| 50 | `Core/Examples/AbstractedLemmas.lean#20@615` | rejected | some fail (1 of 3) | rejected: rec function applied to non-ground arguments |  |
| 51 | `Core/Examples/AbstractedLemmas.lean#21@681` | rejected | some fail (1 of 12) | rejected: polymorphic function with generated lemmas |  |
| 52 | `Core/Examples/AbstractedLemmas.lean#22@758` | rejected | all pass (7) | rejected: polymorphic function with generated lemmas |  |
| 53 | `Core/Examples/AbstractedLemmas.lean#23@814` | rejected (parse/type error) | error | not standalone | Strata rejects it: 2263d0f364.core.st((5, 0)-(14, 2)) ❌ Type checking error. Function 'f': the body, the decr |
| 54 | `Core/Examples/AbstractedLemmas.lean#24@843` | rejected | all pass (5) | rejected: lambdas, function-typed values |  |
| 55 | `Core/Examples/AbstractedLemmas.lean#25@885` | rejected | some fail (1 of 3) | rejected: lambdas, function-typed values |  |
| 56 | `Core/Examples/AbstractedLemmas.lean#26@946` | rejected | some fail (1 of 5) | rejected: polymorphic function with generated lemmas |  |
| 57 | `Core/Examples/AdvancedMaps.lean#1@16` | SAFE | all pass (8) | agree |  |
| 58 | `Core/Examples/AdvancedQuantifiers.lean#1@16` | SAFE | all pass (2) | agree |  |
| 59 | `Core/Examples/AlwaysRunSMT.lean#1@17` | SAFE | all pass (1) | agree |  |
| 60 | `Core/Examples/Axioms.lean#1@17` | TIMEOUT | all pass (4) | (d) | axiom forall y :: f(y) > y; timeout in IcfgBuilder, also with FPandBP |
| 61 | `Core/Examples/Axioms.lean#2@73` | SAFE | all pass (1) | agree |  |
| 62 | `Core/Examples/Axioms.lean#3@116` | SAFE | all pass (1) | agree |  |
| 63 | `Core/Examples/BinaryTreeSize.lean#1@25` | rejected | all pass (22) | rejected: rec function applied to non-ground arguments |  |
| 64 | `Core/Examples/BitVecParse.lean#1@17` | UNSAFE (assertion bitvec64_test, line 6) | some fail (1 of 2) | agree |  |
| 65 | `Core/Examples/CallElim.lean#1@18` | SAFE | all pass (2) | agree |  |
| 66 | `Core/Examples/CollectionLiterals.lean#1@25` | SAFE | all pass (6) | agree |  |
| 67 | `Core/Examples/CollectionLiterals.lean#2@87` | rejected | all pass (16) | rejected: sequences |  |
| 68 | `Core/Examples/CollectionLiterals.lean#3@189` | rejected | all pass (1) | rejected: sequences |  |
| 69 | `Core/Examples/ConstWithValue.lean#1@27` | SAFE | all pass (3) | agree |  |
| 70 | `Core/Examples/ConstWithValue.lean#2@66` | rejected (parse/type error) | error | not standalone | Strata rejects it: 187ff2ab7a.core.st(3, (0-22)) ❌ Type checking error. Impossible to unify bool with int. |
| 71 | `Core/Examples/ConstWithValue.lean#3@84` | SAFE | all pass (1) | agree |  |
| 72 | `Core/Examples/ConstWithValue.lean#4@121` | SAFE | all pass (1) | agree |  |
| 73 | `Core/Examples/Cover.lean#1@18` | rejected | some fail (3 of 6) | rejected: cover |  |
| 74 | `Core/Examples/Cover.lean#2@70` | rejected | some fail (1 of 3) | rejected: cover |  |
| 75 | `Core/Examples/Cover.lean#3@113` | rejected | some fail (1 of 2) | rejected: cover |  |
| 76 | `Core/Examples/Cover.lean#4@149` | rejected | some fail (2 of 5) | rejected: cover |  |
| 77 | `Core/Examples/Cover.lean#5@202` | rejected | some fail (2 of 4) | rejected: cover |  |
| 78 | `Core/Examples/Cover.lean#6@245` | rejected | some fail (1 of 2) | rejected: cover |  |
| 79 | `Core/Examples/Cover.lean#7@278` | rejected | some fail (2 of 4) | rejected: cover |  |
| 80 | `Core/Examples/Cover.lean#8@320` | UNSAFE (assertion test_fail, line 7) | some fail (1 of 2) | agree |  |
| 81 | `Core/Examples/CoverDiagnostics.lean#1@17` | rejected | some fail (2 of 2) | rejected: cover |  |
| 82 | `Core/Examples/CoverDiagnostics.lean#2@43` | rejected | all pass (2) | rejected: cover |  |
| 83 | `Core/Examples/CoverDiagnostics.lean#3@69` | rejected | some fail (1 of 2) | rejected: cover |  |
| 84 | `Core/Examples/Cvc5FullSaturateQuant.lean#1@22` | SAFE | unknown (1 of 1) | (e) | p(7) follows from the axiom at x = 6; z3 under Strata does not instantiate the trigger p(x+1) |
| 85 | `Core/Examples/Cvc5FullSaturateQuant.lean#2@154` | SAFE | unknown (1 of 1) | (e) | as above, with p(Validity), Validity == 7 |
| 86 | `Core/Examples/Cvc5FullSaturateQuant.lean#3@183` | UNSAFE (assertion q5, line 8) | unknown (1 of 1) | (e) | q(5) does not follow (axiom needs x > 5); Strata cannot confirm the model |
| 87 | `Core/Examples/DDMAxiomsExtraction.lean#1@20` | SAFE | all pass (0) | agree |  |
| 88 | `Core/Examples/DDMTransform.lean#1@17` | SAFE | all pass (1) | agree |  |
| 89 | `Core/Examples/DatatypeAlias.lean#1@24` | SAFE | all pass (2) | agree |  |
| 90 | `Core/Examples/DatatypeEnum.lean#1@31` | SAFE | all pass (4) | agree |  |
| 91 | `Core/Examples/DatatypeEnum.lean#2@88` | SAFE | all pass (3) | agree |  |
| 92 | `Core/Examples/DatatypeEnum.lean#3@143` | SAFE | all pass (2) | agree |  |
| 93 | `Core/Examples/DatatypeList.lean#1@33` | SAFE | all pass (5) | agree |  |
| 94 | `Core/Examples/DatatypeList.lean#2@104` | SAFE | all pass (2) | agree |  |
| 95 | `Core/Examples/DatatypeList.lean#3@152` | SAFE | all pass (2) | agree |  |
| 96 | `Core/Examples/DatatypeList.lean#4@197` | SAFE | all pass (2) | agree |  |
| 97 | `Core/Examples/DatatypeList.lean#5@245` | SAFE | all pass (3) | agree |  |
| 98 | `Core/Examples/DatatypeList.lean#6@302` | SAFE | all pass (2) | agree |  |
| 99 | `Core/Examples/DatatypeList.lean#7@348` | SAFE | all pass (5) | agree |  |
| 100 | `Core/Examples/DatatypeList.lean#8@423` | SAFE | all pass (4) | agree |  |
| 101 | `Core/Examples/DatatypeList.lean#9@479` | SAFE | all pass (3) | agree |  |
| 102 | `Core/Examples/DatatypeList.lean#10@535` | SAFE | all pass (2) | agree |  |
| 103 | `Core/Examples/DatatypeOption.lean#1@32` | SAFE | all pass (5) | agree |  |
| 104 | `Core/Examples/DatatypeOption.lean#2@102` | SAFE | all pass (2) | agree |  |
| 105 | `Core/Examples/DatatypeOption.lean#3@150` | SAFE | all pass (2) | agree |  |
| 106 | `Core/Examples/DatatypeOption.lean#4@195` | SAFE | all pass (2) | agree |  |
| 107 | `Core/Examples/DatatypeOption.lean#5@243` | SAFE | all pass (3) | agree |  |
| 108 | `Core/Examples/DatatypeOption.lean#6@300` | SAFE | all pass (2) | agree |  |
| 109 | `Core/Examples/DatatypeOption.lean#7@346` | SAFE | all pass (3) | agree |  |
| 110 | `Core/Examples/DatatypeTree.lean#1@32` | SAFE | all pass (5) | agree |  |
| 111 | `Core/Examples/DatatypeTree.lean#2@102` | SAFE | all pass (2) | agree |  |
| 112 | `Core/Examples/DatatypeTree.lean#3@150` | SAFE | all pass (2) | agree |  |
| 113 | `Core/Examples/DatatypeTree.lean#4@195` | SAFE | all pass (2) | agree |  |
| 114 | `Core/Examples/DatatypeTree.lean#5@243` | SAFE | all pass (3) | agree |  |
| 115 | `Core/Examples/DatatypeTree.lean#6@300` | SAFE | all pass (2) | agree |  |
| 116 | `Core/Examples/DatatypeTree.lean#7@346` | SAFE | all pass (11) | agree |  |
| 117 | `Core/Examples/DatatypeTree.lean#8@449` | SAFE | all pass (6) | agree |  |
| 118 | `Core/Examples/DatatypeTree.lean#9@525` | SAFE | all pass (3) | agree |  |
| 119 | `Core/Examples/DatatypeTree.lean#10@581` | SAFE | all pass (3) | agree |  |
| 120 | `Core/Examples/DisableCSE.lean#1@29` | SAFE | all pass (1) | agree |  |
| 121 | `Core/Examples/DisableCSE.lean#2@77` | UNSAFE (postcondition CseProbeFail_ensures_2, line 6) | some fail (1 of 1) | agree |  |
| 122 | `Core/Examples/DivShiftSMTMeaning.lean#1@65` | UNSAFE (assertion divT_zero_open, line 10) | some fail (1 of 5) | agree |  |
| 123 | `Core/Examples/EqualitySimplification.lean#1@68` | rejected | all pass (2) | rejected: strings, regex |  |
| 124 | `Core/Examples/EqualitySimplification.lean#2@113` | SAFE | all pass (3) | agree |  |
| 125 | `Core/Examples/EqualitySimplification.lean#3@137` | SAFE | all pass (1) | agree |  |
| 126 | `Core/Examples/EqualitySimplification.lean#4@157` | SAFE | all pass (1) | agree |  |
| 127 | `Core/Examples/EqualitySimplification.lean#5@179` | rejected | some fail (1 of 1) | rejected: cover |  |
| 128 | `Core/Examples/EqualitySimplification.lean#6@202` | UNSAFE (assertion refuted, line 7) | some fail (1 of 2) | agree |  |
| 129 | `Core/Examples/EqualitySimplification.lean#7@246` | UNSAFE (assertion afterBranch, line 19) | some fail (2 of 5) | agree |  |
| 130 | `Core/Examples/EqualitySimplification.lean#8@291` | SAFE | all pass (2) | agree |  |
| 131 | `Core/Examples/EqualitySimplification.lean#9@318` | SAFE | all pass (1) | agree |  |
| 132 | `Core/Examples/EqualitySimplification.lean#10@344` | SAFE | all pass (1) | agree |  |
| 133 | `Core/Examples/EqualitySimplification.lean#11@368` | SAFE | all pass (1) | agree |  |
| 134 | `Core/Examples/EqualitySimplification.lean#12@415` | UNSAFE (assertion defDropped, line 19) | some fail (1 of 5) | agree |  |
| 135 | `Core/Examples/EqualitySimplification.lean#13@471` | rejected (parse/type error) | error | not standalone | Strata rejects it: 3240c0c874.core.st(6, (4-28)) ❌ Type checking error. Procedure 'P': Variable l of type L a |
| 136 | `Core/Examples/EqualitySimplification.lean#14@499` | SAFE | all pass (1) | agree |  |
| 137 | `Core/Examples/EqualitySimplification.lean#15@525` | SAFE | all pass (2) | agree |  |
| 138 | `Core/Examples/EqualitySimplification.lean#16@602` | UNSAFE (assertion paramNotGlobal, line 6) | some fail (1 of 1) | agree |  |
| 139 | `Core/Examples/EqualitySimplification.lean#17@625` | rejected | some fail (1 of 1) | rejected: axiom or distinct after the first procedure |  |
| 140 | `Core/Examples/EqualitySimplification.lean#18@652` | SAFE | all pass (2) | agree |  |
| 141 | `Core/Examples/EqualitySimplification.lean#19@683` | rejected | all pass (1) | rejected: strings, regex |  |
| 142 | `Core/Examples/EqualitySimplification.lean#20@710` | SAFE | all pass (1) | agree |  |
| 143 | `Core/Examples/EqualitySimplification.lean#21@742` | ERROR | all pass (1) | (d) | Ultimate: "support for alternating quantifiers not yet implemented" (assume forall, assume exists) |
| 144 | `Core/Examples/EqualitySimplification.lean#22@935` | SAFE | all pass (1) | agree |  |
| 145 | `Core/Examples/EqualitySimplification.lean#23@972` | rejected | some fail (4 of 5) | rejected: axiom or distinct after the first procedure |  |
| 146 | `Core/Examples/EqualitySimplification.lean#24@1015` | SAFE | all pass (2) | agree |  |
| 147 | `Core/Examples/EqualitySimplification.lean#25@1048` | SAFE | all pass (2) | agree |  |
| 148 | `Core/Examples/EqualitySimplification.lean#26@1081` | SAFE | all pass (2) | agree |  |
| 149 | `Core/Examples/EqualitySimplification.lean#27@1144` | rejected | all pass (3) | rejected: datatype quantifier that needs a witness |  |
| 150 | `Core/Examples/EqualitySimplification.lean#28@1178` | SAFE | all pass (1) | agree |  |
| 151 | `Core/Examples/EqualitySimplification.lean#29@1195` | ERROR | some fail (3 of 4) | (d) | Ultimate: "support for alternating quantifiers not yet implemented" |
| 152 | `Core/Examples/EqualitySimplification.lean#30@1227` | rejected | some fail (1 of 5) | rejected: lambdas, function-typed values |  |
| 153 | `Core/Examples/EqualitySimplification.lean#31@1259` | rejected | some fail (4 of 6) | rejected: cover |  |
| 154 | `Core/Examples/EqualitySimplification.lean#32@1384` | UNSAFE (assertion notAllOnes, line 24) | some fail (3 of 14) | agree |  |
| 155 | `Core/Examples/EqualitySimplification.lean#33@1443` | UNSAFE (assertion outsideAll, line 5) | some fail (1 of 1) | agree |  |
| 156 | `Core/Examples/EqualitySimplification.lean#34@1473` | rejected | some fail (2 of 8) | rejected: cover |  |
| 157 | `Core/Examples/EqualitySimplification.lean#35@1653` | rejected | some fail (4 of 26) | rejected: strings, regex |  |
| 158 | `Core/Examples/EqualitySimplification.lean#36@1747` | rejected | some fail (1 of 10) | rejected: strings, regex |  |
| 159 | `Core/Examples/EqualitySimplification.lean#37@1813` | rejected | unknown (1 of 1) | rejected: strings, regex |  |
| 160 | `Core/Examples/EqualitySimplification.lean#38@1837` | rejected | all pass (2) | rejected: strings, regex |  |
| 161 | `Core/Examples/EqualitySimplification.lean#39@2063` | UNSAFE (assertion andFalse, line 25) | some fail (8 of 17) | agree |  |
| 162 | `Core/Examples/EqualitySimplification.lean#40@2176` | SAFE | all pass (2) | agree |  |
| 163 | `Core/Examples/EqualitySimplification.lean#41@2211` | rejected | some fail (1 of 3) | rejected: axiom or distinct after the first procedure |  |
| 164 | `Core/Examples/EqualitySimplification.lean#42@2246` | SAFE | all pass (1) | agree |  |
| 165 | `Core/Examples/EqualitySimplification.lean#43@2270` | SAFE | all pass (1) | agree |  |
| 166 | `Core/Examples/EqualitySimplification.lean#44@2301` | SAFE | all pass (1) | agree |  |
| 167 | `Core/Examples/EqualitySimplification.lean#45@2408` | SAFE | all pass (3) | agree |  |
| 168 | `Core/Examples/EqualitySimplification.lean#46@2462` | UNSAFE (lemma noSolution, line 6) | some fail (1 of 4) | agree |  |
| 169 | `Core/Examples/EqualitySimplification.lean#47@2498` | rejected | some fail (2 of 14) | rejected: axiom or distinct after the first procedure |  |
| 170 | `Core/Examples/EqualitySimplification.lean#48@2558` | SAFE | all pass (2) | agree |  |
| 171 | `Core/Examples/EqualitySimplification.lean#49@2586` | UNSAFE (lemma wrongType, line 5) | some fail (1 of 3) | agree |  |
| 172 | `Core/Examples/EqualitySimplification.lean#50@2635` | rejected | unknown (1 of 6) | rejected: cover |  |
| 173 | `Core/Examples/EqualitySimplification.lean#51@2696` | SAFE | all pass (1) | agree |  |
| 174 | `Core/Examples/EqualitySimplification.lean#52@2728` | SAFE | all pass (3) | agree |  |
| 175 | `Core/Examples/EqualitySimplification.lean#53@2778` | SAFE | all pass (2) | agree |  |
| 176 | `Core/Examples/EqualitySimplification.lean#54@3362` | UNSAFE (assertion stale, line 10) | unknown (2 of 3) | (a) | the loop is iterated: x == 2 in the first iteration; Strata cuts the loop (no invariant) |
| 177 | `Core/Examples/Exit.lean#1@16` | SAFE | all pass (7) | agree |  |
| 178 | `Core/Examples/FailingAssertion.lean#1@16` | UNSAFE (assertion assert_0, line 10) | some fail (1 of 1) | agree |  |
| 179 | `Core/Examples/FailingAssertion.lean#2@64` | UNSAFE (assertion assert_0, line 8) | some fail (3 of 3) | agree |  |
| 180 | `Core/Examples/FreeRequireEnsure.lean#1@17` | SAFE | unknown (1 of 2) | (a) | the call enters Proc: g = 16 contradicts free ensures g < 10, so the assert after the call is unreachable |
| 181 | `Core/Examples/FunctionPreconditions.lean#1@18` | SAFE | all pass (1) | agree |  |
| 182 | `Core/Examples/FunctionPreconditions.lean#2@41` | SAFE | all pass (0) | agree |  |
| 183 | `Core/Examples/FunctionPreconditions.lean#3@63` | SAFE | all pass (2) | agree |  |
| 184 | `Core/Examples/FunctionPreconditions.lean#4@97` | SAFE | all pass (0) | agree |  |
| 185 | `Core/Examples/FunctionPreconditions.lean#5@119` | SAFE | all pass (2) | agree |  |
| 186 | `Core/Examples/FunctionPreconditions.lean#6@149` | SAFE | all pass (2) | agree |  |
| 187 | `Core/Examples/FunctionPreconditions.lean#7@178` | UNSAFE (check badDiv_body_calls_Int.SafeDiv_0, line 3) | some fail (1 of 1) | agree |  |
| 188 | `Core/Examples/FunctionPreconditions.lean#8@200` | SAFE | all pass (1) | agree |  |
| 189 | `Core/Examples/FunctionPreconditions.lean#9@224` | SAFE | all pass (1) | agree |  |
| 190 | `Core/Examples/FunctionPreconditions.lean#10@252` | SAFE | all pass (2) | agree |  |
| 191 | `Core/Examples/FunctionPreconditions.lean#11@287` | SAFE | all pass (2) | agree |  |
| 192 | `Core/Examples/FunctionPreconditions.lean#12@319` | rejected (parse/type error) | error | not standalone | Strata rejects it: Core DDM translation errors: local function 'addPositive': preconditions are not supported |
| 193 | `Core/Examples/FunctionPreconditions.lean#13@343` | SAFE | all pass (3) | agree |  |
| 194 | `Core/Examples/Functions.lean#1@17` | SAFE | all pass (2) | agree |  |
| 195 | `Core/Examples/Functions.lean#2@79` | SAFE | all pass (1) | agree |  |
| 196 | `Core/Examples/Functions.lean#3@112` | SAFE | all pass (1) | agree |  |
| 197 | `Core/Examples/Functions.lean#4@149` | SAFE | all pass (1) | agree |  |
| 198 | `Core/Examples/Functions.lean#5@169` | rejected | all pass (1) | rejected: polymorphic procedure |  |
| 199 | `Core/Examples/GenSMTVCsAxioms.lean#1@28` | SAFE | all pass (1) | agree |  |
| 200 | `Core/Examples/GenSMTVCsAxioms.lean#2@54` | SAFE | all pass (1) | agree |  |
| 201 | `Core/Examples/GenSMTVCsAxioms.lean#3@84` | SAFE | all pass (1) | agree |  |
| 202 | `Core/Examples/GenSMTVCsDenotation.lean#1@23` | SAFE | all pass (1) | agree |  |
| 203 | `Core/Examples/GenSMTVCsDenotation.lean#2@39` | SAFE | all pass (1) | agree |  |
| 204 | `Core/Examples/GenSMTVCsDivAbs.lean#1@23` | SAFE | all pass (3) | agree |  |
| 205 | `Core/Examples/GenSMTVCsDivZero.lean#1@25` | SAFE | all pass (4) | agree |  |
| 206 | `Core/Examples/GenSMTVCsDivZero.lean#2@38` | UNSAFE (assertion div_zero_probe, line 4) | some fail (1 of 1) | agree |  |
| 207 | `Core/Examples/GenSMTVCsFuncPrecond.lean#1@36` | SAFE | all pass (3) | agree |  |
| 208 | `Core/Examples/GenSMTVCsModule.lean#1@30` | SAFE | all pass (2) | agree |  |
| 209 | `Core/Examples/GenSMTVCsPhaseError.lean#1@26` | rejected (parse/type error) | error | not standalone | Strata rejects it: eda91142c9.core.st(5, (2-12)) ❌ Type checking error. Procedure 'bad': Impossible to unify  |
| 210 | `Core/Examples/GenSMTVCsSafeOps.lean#1@30` | SAFE | all pass (8) | agree |  |
| 211 | `Core/Examples/GenSMTVCsShapes.lean#1@24` | rejected | unknown (1 of 3) | rejected: type with parameters |  |
| 212 | `Core/Examples/HaveSyntax.lean#1@25` | rejected | all pass (3) | rejected: lambdas, function-typed values |  |
| 213 | `Core/Examples/Havoc.lean#1@17` | UNSAFE (assertion x_eq_1, line 7) | some fail (1 of 1) | agree |  |
| 214 | `Core/Examples/Lemmas.lean#1@25` | UNSAFE (lemma f_big, line 8) | unknown (1 of 3) | (e) | lemma f(0) > 1 is false (f = 1 satisfies the axiom f(x) > 0); Strata cannot confirm the model |
| 215 | `Core/Examples/Lemmas.lean#2@60` | UNSAFE (assertion uses_f_big, line 8) | some fail (2 of 2) | agree |  |
| 216 | `Core/Examples/Lemmas.lean#3@95` | rejected | all pass (1) | rejected: polymorphic lemma |  |
| 217 | `Core/Examples/Lemmas.lean#4@118` | rejected (parse/type error) | error | not standalone | Strata rejects it: 2122555f20.core.st(3, (0-32)) ❌ Type checking error. Error in lemma bad: Rigid type variab |
| 218 | `Core/Examples/Lemmas.lean#5@144` | UNSAFE (check ldiv_calls_Int.SafeDiv_0, line 3) | some fail (2 of 3) | agree |  |
| 219 | `Core/Examples/Lemmas.lean#6@173` | SAFE | all pass (2) | agree |  |
| 220 | `Core/Examples/Lemmas.lean#7@199` | rejected | some fail (1 of 1) | rejected: axiom or distinct after the first procedure |  |
| 221 | `Core/Examples/Lemmas.lean#8@224` | UNSAFE (check P_pre_L_calls_g_0, line 8) | some fail (3 of 4) | agree |  |
| 222 | `Core/Examples/Lemmas.lean#9@266` | UNSAFE (check assert_a_body_calls_Int.SafeDiv_0_1, line 7) | some fail (2 of 3) | agree |  |
| 223 | `Core/Examples/Lemmas.lean#10@296` | UNSAFE (check assert_a_body_calls_Int.SafeDiv_0_1, line 4) | some fail (2 of 3) | agree |  |
| 224 | `Core/Examples/Lemmas.lean#11@330` | UNSAFE (check assert_a_calls_Int.SafeDiv_0_1, line 4) | some fail (2 of 3) | agree |  |
| 225 | `Core/Examples/Lemmas.lean#12@364` | UNSAFE (postcondition uses_old, line 6) | some fail (1 of 2) | agree |  |
| 226 | `Core/Examples/Lemmas.lean#13@393` | UNSAFE (check twoDiv_body_calls_Int.SafeDiv_1, line 3) | some fail (1 of 2) | agree |  |
| 227 | `Core/Examples/Lemmas.lean#14@424` | UNSAFE (check f_precond_calls_Int.SafeDiv_0, line 3) | some fail (2 of 2) | agree |  |
| 228 | `Core/Examples/Lemmas.lean#15@451` | UNSAFE (lemma lx, line 5) | some fail (1 of 1) | agree |  |
| 229 | `Core/Examples/Lemmas.lean#16@473` | UNSAFE (check f_body_calls_Int.SafeDiv_0, line 5) | some fail (1 of 1) | agree |  |
| 230 | `Core/Examples/Lemmas.lean#17@495` | rejected | all pass (1) | rejected: lambdas, function-typed values |  |
| 231 | `Core/Examples/Loops.lean#1@38` | UNSAFE (check measure_decrease, line 11) | unknown (1 of 4) | (a) | `decreases n` (marked WRONG in the source) does not decrease; Strata reports the cut loop's check unknown |
| 232 | `Core/Examples/Loops.lean#2@107` | TIMEOUT | all pass (8) | (d) | nonlinear invariant (Gauss sum); SAFE with FPandBP |
| 233 | `Core/Examples/Loops.lean#3@207` | TIMEOUT | all pass (7) | (d) | nonlinear invariants; SAFE with FPandBP |
| 234 | `Core/Examples/Loops.lean#4@334` | SAFE | all pass (6) | agree |  |
| 235 | `Core/Examples/Loops.lean#5@405` | UNSAFE (check loop_measure_calls_Int.SafeDiv_0, line 11) | some fail (1 of 6) | agree |  |
| 236 | `Core/Examples/Loops.lean#6@464` | UNSAFE (check loop_measure_end_calls_Int.SafeDiv_0, line 13) | unknown (2 of 5) | (a) | k reaches 0 after the first iteration, so the measure i / k divides by zero; Strata havocs k at the cut |
| 237 | `Core/Examples/Loops.lean#7@520` | UNSAFE (check loop_invariant_end_calls_Int.SafeDiv_0, line 9) | unknown (2 of 6) | (a) | at loop exit i == n, so the invariant divides by zero; Strata reports the cut loop's check unknown |
| 238 | `Core/Examples/Map.lean#1@16` | UNSAFE (assertion a_one_true, line 9) | some fail (1 of 2) | agree |  |
| 239 | `Core/Examples/Map.lean#2@72` | SAFE | unknown (1 of 1) | (a) | map extensionality: Ultimate's maps are extensional (PLAN, known difference) |
| 240 | `Core/Examples/MapBranching.lean#1@16` | SAFE | all pass (1) | agree |  |
| 241 | `Core/Examples/MapSplit.lean#1@18` | rejected | all pass (4) | rejected: map operation |  |
| 242 | `Core/Examples/MutualDatatypes.lean#1@27` | SAFE | all pass (6) | agree |  |
| 243 | `Core/Examples/MutualDatatypes.lean#2@95` | SAFE | all pass (8) | agree |  |
| 244 | `Core/Examples/MutualDatatypes.lean#3@179` | SAFE | all pass (4) | agree |  |
| 245 | `Core/Examples/MutualDatatypes.lean#4@242` | rejected | all pass (6) | rejected: datatype with type parameters |  |
| 246 | `Core/Examples/MutualDatatypes.lean#5@310` | rejected | all pass (12) | rejected: datatype with type parameters |  |
| 247 | `Core/Examples/NoFilterWFProc.lean#1@21` | SAFE | all pass (3) | agree |  |
| 248 | `Core/Examples/NoFilterWFProc.lean#2@63` | UNSAFE (check bad_body_calls_Int.SafeDiv_0, line 7) | some fail (1 of 2) | agree |  |
| 249 | `Core/Examples/OldExpressions.lean#1@17` | SAFE | all pass (9) | agree |  |
| 250 | `Core/Examples/OpaqueDomainFullCheck.lean#1@35` | UNSAFE (assertion R_check, line 11) | some fail (1 of 1) | agree |  |
| 251 | `Core/Examples/PolyTypeArgsOrder.lean#1@28` | UNSAFE (assertion k_decl, line 9) | some fail (1 of 2) | agree |  |
| 252 | `Core/Examples/PolyTypeArgsOrder.lean#2@42` | UNSAFE (assertion k_decl, line 9) | some fail (1 of 2) | agree |  |
| 253 | `Core/Examples/ProcedureCall.lean#1@18` | SAFE | all pass (8) | agree |  |
| 254 | `Core/Examples/ProcedureCall.lean#2@113` | SAFE | all pass (0) | agree |  |
| 255 | `Core/Examples/Quantifiers.lean#1@15` | UNSAFE (postcondition bad, line 5) | some fail (1 of 3) | agree |  |
| 256 | `Core/Examples/Quantifiers.lean#2@29` | SAFE | all pass (3) | agree |  |
| 257 | `Core/Examples/QuantifiersWithTypeAliases.lean#1@16` | SAFE | all pass (1) | agree |  |
| 258 | `Core/Examples/RealBitVector.lean#1@17` | UNSAFE (assertion real_add_ge_bad, line 12) | some fail (1 of 2) | agree |  |
| 259 | `Core/Examples/RealBitVector.lean#2@75` | SAFE | all pass (2) | agree |  |
| 260 | `Core/Examples/RealBitVector.lean#3@140` | UNSAFE (assertion bad_shift, line 10) | some fail (1 of 7) | agree |  |
| 261 | `Core/Examples/RealSMTMeaning.lean#1@53` | UNSAFE (assertion div_zero_unconstrained, line 6) | some fail (2 of 9) | agree |  |
| 262 | `Core/Examples/RecursiveProcIte.lean#1@16` | SAFE | all pass (2) | agree |  |
| 263 | `Core/Examples/Regex.lean#1@16` | rejected | all pass (9) | rejected: strings, regex |  |
| 264 | `Core/Examples/Regex.lean#2@100` | rejected | unknown (2 of 2) | rejected: strings, regex |  |
| 265 | `Core/Examples/Regex.lean#3@147` | rejected | all pass (1) | rejected: strings, regex |  |
| 266 | `Core/Examples/RemoveIrrelevantAxioms.lean#1@16` | rejected | unknown (10 of 12) | rejected: type with parameters |  |
| 267 | `Core/Examples/RemoveIrrelevantAxioms.lean#2@279` | SAFE | all pass (1) | agree |  |
| 268 | `Core/Examples/RemoveIrrelevantAxioms.lean#3@292` | SAFE | all pass (1) | agree |  |
| 269 | `Core/Examples/RemoveIrrelevantDatatypes.lean#1@64` | SAFE | all pass (1) | agree |  |
| 270 | `Core/Examples/RemoveIrrelevantDatatypes.lean#2@100` | UNSAFE (assertion goal, line 14) | some fail (1 of 1) | agree |  |
| 271 | `Core/Examples/RemoveIrrelevantDatatypes.lean#3@123` | rejected | all pass (1) | rejected: datatype quantifier that needs a witness |  |
| 272 | `Core/Examples/RemoveIrrelevantDatatypes.lean#4@148` | rejected | all pass (1) | rejected: datatype quantifier that needs a witness |  |
| 273 | `Core/Examples/RemoveIrrelevantDatatypes.lean#5@175` | SAFE | all pass (1) | agree |  |
| 274 | `Core/Examples/RemoveIrrelevantDatatypes.lean#6@203` | SAFE | all pass (1) | agree |  |
| 275 | `Core/Examples/RemoveIrrelevantDatatypes.lean#7@244` | SAFE | all pass (1) | agree |  |
| 276 | `Core/Examples/RemoveIrrelevantDatatypes.lean#8@278` | SAFE | all pass (1) | agree |  |
| 277 | `Core/Examples/RemoveIrrelevantDatatypes.lean#9@305` | rejected | all pass (1) | rejected: datatype with type parameters |  |
| 278 | `Core/Examples/RemoveIrrelevantDatatypes.lean#10@361` | SAFE | all pass (2) | agree |  |
| 279 | `Core/Examples/SafeMap.lean#1@17` | rejected | some fail (1 of 9) | rejected: cover |  |
| 280 | `Core/Examples/SatisfiablePaths.lean#1@28` | UNSAFE (assertion flag_set, line 14) | some fail (1 of 3) | agree |  |
| 281 | `Core/Examples/SatisfiablePaths.lean#2@105` | rejected | some fail (1 of 2) | rejected: cover |  |
| 282 | `Core/Examples/SatisfiablePaths.lean#3@175` | rejected | some fail (2 of 2) | rejected: cover |  |
| 283 | `Core/Examples/SatisfiablePaths.lean#4@205` | UNSAFE (assertion defs_only, line 5) | some fail (1 of 1) | agree |  |
| 284 | `Core/Examples/SelectiveVerification.lean#1@18` | UNSAFE (precondition n_positive of Helper, line 19) | some fail (1 of 6) | agree |  |
| 285 | `Core/Examples/Seq.lean#1@17` | rejected | unknown (1 of 8) | rejected: sequences |  |
| 286 | `Core/Examples/Seq.lean#2@110` | rejected | unknown (1 of 20) | rejected: sequences |  |
| 287 | `Core/Examples/Seq.lean#3@254` | rejected | all pass (4) | rejected: sequences |  |
| 288 | `Core/Examples/Seq.lean#4@321` | rejected | all pass (3) | rejected: sequences |  |
| 289 | `Core/Examples/Seq.lean#5@386` | rejected | all pass (2) | rejected: sequences |  |
| 290 | `Core/Examples/Seq.lean#6@443` | rejected | all pass (2) | rejected: sequences |  |
| 291 | `Core/Examples/Seq.lean#7@486` | rejected | unknown (1 of 3) | rejected: sequences |  |
| 292 | `Core/Examples/Seq.lean#8@523` | rejected | unknown (1 of 2) | rejected: sequences |  |
| 293 | `Core/Examples/Seq.lean#9@555` | rejected | all pass (8) | rejected: sequences |  |
| 294 | `Core/Examples/Seq.lean#10@613` | rejected | unknown (1 of 2) | rejected: sequences |  |
| 295 | `Core/Examples/Seq.lean#11@646` | rejected | unknown (4 of 8) | rejected: sequences |  |
| 296 | `Core/Examples/Seq.lean#12@699` | rejected | unknown (1 of 3) | rejected: sequences |  |
| 297 | `Core/Examples/Seq.lean#13@737` | rejected | unknown (3 of 5) [--vcgen symexec] | rejected: sequences |  |
| 298 | `Core/Examples/SeqAgreementEmission.lean#1@73` | rejected | all pass (1) | rejected: sequences |  |
| 299 | `Core/Examples/SeqAgreementEmission.lean#2@93` | rejected | all pass (2) | rejected: sequences |  |
| 300 | `Core/Examples/SeqAgreementEmission.lean#3@116` | rejected | all pass (4) | rejected: sequences |  |
| 301 | `Core/Examples/Set.lean#1@18` | rejected | all pass (6) | rejected: sets |  |
| 302 | `Core/Examples/Set.lean#2@85` | rejected | all pass (1) | rejected: sets |  |
| 303 | `Core/Examples/Set.lean#3@168` | rejected | some fail (1 of 1) | rejected: sets |  |
| 304 | `Core/Examples/Set.lean#4@208` | rejected | unknown (1 of 1) | rejected: sets |  |
| 305 | `Core/Examples/Set.lean#5@237` | rejected | unknown (1 of 1) | rejected: sets |  |
| 306 | `Core/Examples/Set.lean#6@257` | rejected | unknown (1 of 1) | rejected: sets |  |
| 307 | `Core/Examples/Set.lean#7@289` | rejected | unknown (1 of 1) | rejected: sets |  |
| 308 | `Core/Examples/Set.lean#8@308` | rejected | unknown (1 of 1) | rejected: sets |  |
| 309 | `Core/Examples/Set.lean#9@323` | rejected | unknown (1 of 1) | rejected: sequences |  |
| 310 | `Core/Examples/Set.lean#10@340` | rejected | some fail (1 of 2) | rejected: sets |  |
| 311 | `Core/Examples/Set.lean#11@389` | rejected | unknown (1 of 1) | rejected: sets |  |
| 312 | `Core/Examples/Set.lean#12@410` | rejected | unknown (1 of 1) | rejected: sets |  |
| 313 | `Core/Examples/Set.lean#13@444` | rejected | unknown (1 of 1) | rejected: sets |  |
| 314 | `Core/Examples/Set.lean#14@473` | rejected | all pass (1) | rejected: sets |  |
| 315 | `Core/Examples/Set.lean#15@520` | rejected | some fail (2 of 2) | rejected: sets |  |
| 316 | `Core/Examples/Set.lean#16@551` | SAFE | all pass (1) | agree |  |
| 317 | `Core/Examples/Set.lean#17@577` | rejected | unknown (1 of 1) | rejected: sets |  |
| 318 | `Core/Examples/Set.lean#18@610` | rejected | unknown (1 of 1) | rejected: sets |  |
| 319 | `Core/Examples/Set.lean#19@641` | rejected | unknown (1 of 1) | rejected: sets |  |
| 320 | `Core/Examples/Set.lean#20@675` | rejected | unknown (1 of 1) | rejected: sets |  |
| 321 | `Core/Examples/Set.lean#21@699` | rejected | some fail (1 of 2) | rejected: sets |  |
| 322 | `Core/Examples/Set.lean#22@732` | rejected | some fail (1 of 1) | rejected: sets |  |
| 323 | `Core/Examples/Set.lean#23@750` | rejected | unknown (1 of 1) | rejected: sets |  |
| 324 | `Core/Examples/Set.lean#24@777` | rejected | all pass (1) | rejected: sets |  |
| 325 | `Core/Examples/Set.lean#25@824` | rejected | unknown (1 of 1) | rejected: sets |  |
| 326 | `Core/Examples/Set.lean#26@855` | rejected | unknown (1 of 1) | rejected: datatype with type parameters |  |
| 327 | `Core/Examples/Set.lean#27@887` | rejected | unknown (1 of 1) | rejected: sets |  |
| 328 | `Core/Examples/SimpleProc.lean#1@17` | SAFE | all pass (2) | agree |  |
| 329 | `Core/Examples/String.lean#1@21` | rejected | all pass (39) | rejected: strings, regex |  |
| 330 | `Core/Examples/SubstFvarsCaptureTests.lean#1@28` | UNSAFE (assertion fooEq, line 8) | some fail (1 of 1) | agree |  |
| 331 | `Core/Examples/SubstFvarsCaptureTests.lean#2@55` | UNSAFE (precondition P_requires_0 of P, line 14) | some fail (1 of 1) | agree |  |
| 332 | `Core/Examples/TermFormula.lean#1@29` | rejected | all pass (62) | rejected: lambdas, function-typed values |  |
| 333 | `Core/Examples/TypeAlias.lean#1@17` | rejected (parse/type error) | error | not standalone | Strata rejects it: 055b470a2f.core.st(10, (2-50)) ❌ Type checking error. Procedure 'P': Impossible to unify ( |
| 334 | `Core/Examples/TypeAlias.lean#2@45` | rejected | all pass (1) | rejected: type with parameters |  |
| 335 | `Core/Examples/TypeAlias.lean#3@102` | SAFE | all pass (1) | agree |  |
| 336 | `Core/Examples/TypeAlias.lean#4@135` | rejected (parse/type error) | error | not standalone | Strata rejects it: 6e318a3631.core.st(2, (0-27)) ❌ Type checking error. Type synonym 'Foo': type argument 'a' |
| 337 | `Core/Examples/TypeAscription.lean#1@30` | rejected (parse/type error) | error | not standalone | Strata rejects it: 3f3c846de3.core.st(6, (0-30)) ❌ Type checking error. Axiom 'szEmp' leaves a type undetermi |
| 338 | `Core/Examples/TypeAscription.lean#2@50` | rejected | all pass (3) | rejected: sequences |  |
| 339 | `Core/Examples/TypeAscription.lean#3@91` | rejected | all pass (3) | rejected: sequences |  |
| 340 | `Core/Examples/TypeAscription.lean#4@199` | rejected | some fail (3 of 5) | rejected: datatype with type parameters |  |
| 341 | `Core/Examples/TypeAscription.lean#5@252` | rejected (parse/type error) | error | not standalone | Strata rejects it: 858e5210d8.core.st((5, 0)-(9, 2)) ❌ Type checking error. recursive function 'len': decreas |
| 342 | `Core/Examples/TypeAscription.lean#6@272` | SAFE | all pass (1) | agree |  |
| 343 | `Core/Examples/TypeAscription.lean#7@293` | rejected | all pass (1) | rejected: lambdas, function-typed values |  |
| 344 | `Core/Examples/TypeAscription.lean#8@334` | UNSAFE (assertion wrong, line 11) | unknown (1 of 3) | (e) | f(3) == 4 is false under axiom f(x) == x; Strata cannot confirm the model |
| 345 | `Core/Examples/TypeAscription.lean#9@351` | UNSAFE (assertion wrong, line 11) | unknown (1 of 3) | (e) | as above, without ascriptions |
| 346 | `Core/Examples/TypeAscription.lean#10@406` | SAFE | all pass (2) | agree |  |
| 347 | `Core/Examples/TypeAscription.lean#11@460` | rejected | all pass (2) | rejected: lambdas, function-typed values |  |
| 348 | `Core/Examples/TypeAscription.lean#12@478` | rejected (parse/type error) | error | not standalone | Strata rejects it: 061da7c171.core.st(8, (2-29)) ❌ Type checking error. Procedure 'P': assertion 'a' leaves a |
| 349 | `Core/Examples/TypeAscription.lean#13@495` | rejected | some fail (1 of 1) | rejected: sequences |  |
| 350 | `Core/Examples/TypeAscription.lean#14@514` | SAFE | all pass (0) | agree |  |
| 351 | `Core/Examples/TypeAscription.lean#15@531` | rejected (parse/type error) | error | not standalone | Strata rejects it: f15f1c1554.core.st((6, 0)-(8, 1)) ❌ Type checking error. Function 'isEmp': the body, the d |
| 352 | `Core/Examples/TypeAscription.lean#16@550` | rejected (parse/type error) | error | not standalone | Strata rejects it: f7313ecc8e.core.st(5, (2-27)) ❌ Type checking error. Procedure 'P': An ascribed expression |
| 353 | `Core/Examples/TypeAscription.lean#17@568` | SAFE | all pass (1) | agree |  |
| 354 | `Core/Examples/TypeAscription.lean#18@584` | rejected (parse/type error) | error | not standalone | Strata rejects it: 7eb6f206cd.core.st(7, (2-36)) ❌ Type checking error. Procedure 'P': Impossible to unify in |
| 355 | `Core/Examples/TypeDecl.lean#1@18` | rejected | all pass (1) | rejected: type with parameters |  |
| 356 | `Core/Examples/TypeDecl.lean#2@52` | rejected (parse/type error) | error | not standalone | Strata rejects it: 4d58dc7594.core.st(8, (2-30)) ❌ Type checking error. Procedure 'P': Impossible to unify (F |
| 357 | `Core/Examples/TypeDecl.lean#3@78` | rejected | all pass (1) | rejected: type with parameters |  |
| 358 | `Core/Examples/TypeDecl.lean#4@115` | rejected (parse/type error) | error | not standalone | Strata rejects it: 5840241345.core.st(2, (0-17)) ❌ Type checking error. This type declaration's name is reser |
| 359 | `Core/Examples/TypeDeclStmt.lean#1@18` | SAFE | all pass (1) | agree |  |
| 360 | `Core/Examples/TypeDeclStmt.lean#2@52` | rejected (parse/type error) | error | not standalone | Strata rejects it: Core DDM translation errors: 9:2: Procedure 'P2': type 'T' is already declared at the prog |
| 361 | `Core/Examples/TypeDeclStmt.lean#3@76` | rejected | all pass (0) | rejected: type with parameters |  |
| 362 | `Core/Examples/TypeDeclStmt.lean#4@116` | rejected | all pass (0) [--vcgen symexec] | rejected: top-level block command |  |
| 363 | `Core/Examples/TypeDeclStmt.lean#5@156` | SAFE | all pass (1) | agree |  |
| 364 | `Core/Examples/TypeDeclStmt.lean#6@190` | rejected | all pass (1) | rejected: type with parameters |  |
| 365 | `Core/Examples/TypeDeclStmt.lean#7@223` | rejected (parse/type error) | error | not standalone | Strata rejects it: Core DDM translation errors: 4:2: Procedure 'P': type 'T' is already declared at the progr |
| 366 | `Core/Examples/TypeDeclStmt.lean#8@244` | rejected (parse/type error) | error | not standalone | Strata rejects it: Core DDM translation errors: 7:4: Procedure 'P': type 'T' is already declared at the progr |
| 367 | `Core/Examples/TypeVarImplicitlyQuantified.lean#1@17` | SAFE | all pass (0) | agree |  |
| 368 | `Core/Examples/UnreachableAssert.lean#1@16` | SAFE | all pass (3) | agree |  |
| 369 | `Core/Examples/VerdictNamedConstructors.lean#1@31` | UNSAFE (assertion fails_sat, line 20) | some fail (3 of 6) | agree |  |
| 370 | `StrataTest/Transform/CounterFixtures/Account.core.st` | rejected | unknown (1 of 13) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 371 | `StrataTest/Transform/CounterFixtures/AllocationChoice.core.st` | rejected | error [--heap-api on] | not standalone | Strata rejects it, also with --heap-api on: AllocationChoice.core.st((4, 0)-(6, 28)) heapWellFormed (reserve comparisons): noRoom: com |
| 372 | `StrataTest/Transform/CounterFixtures/AllocationLaws.core.st` | rejected | unknown (1 of 10) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 373 | `StrataTest/Transform/CounterFixtures/AllocationReserve.core.st` | rejected | error [--heap-api on] | not standalone | Strata rejects it, also with --heap-api on: AllocationReserve.core.st((10, 0)-(14, 2)) heapWellFormed (reserve comparisons): full: com |
| 374 | `StrataTest/Transform/CounterFixtures/AssumedAllocatesExactly.core.st` | rejected | some fail (2 of 7) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 375 | `StrataTest/Transform/CounterFixtures/CFGLoop.core.st` | rejected | unknown (2 of 18) [--heap-api on --vcgen symexec] | heap API | Strata verifies it with --heap-api on |
| 376 | `StrataTest/Transform/CounterFixtures/CallerDatatypeScope.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 377 | `StrataTest/Transform/CounterFixtures/CheckedFieldAccess.core.st` | rejected | some fail (2 of 9) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 378 | `StrataTest/Transform/CounterFixtures/ClientAllocationName.core.st` | rejected | unknown (1 of 4) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 379 | `StrataTest/Transform/CounterFixtures/DistinctObjectWrite.core.st` | rejected | unknown (1 of 2) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 380 | `StrataTest/Transform/CounterFixtures/EscapedFootprint.core.st` | rejected | unknown (3 of 3) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 381 | `StrataTest/Transform/CounterFixtures/FailoverReturn.core.st` | rejected | unknown (1 of 4) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 382 | `StrataTest/Transform/CounterFixtures/FailoverReturnFixed.core.st` | rejected | all pass (4) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 383 | `StrataTest/Transform/CounterFixtures/FootprintObjects.core.st` | rejected | all pass (2) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 384 | `StrataTest/Transform/CounterFixtures/FootprintSnapshots.core.st` | rejected | all pass (9) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 385 | `StrataTest/Transform/CounterFixtures/FootprintUnion.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 386 | `StrataTest/Transform/CounterFixtures/ForwardObserver.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 387 | `StrataTest/Transform/CounterFixtures/FrameWriteClosure.core.st` | rejected | unknown (1 of 3) [--heap-api on --vcgen symexec] | heap API | Strata verifies it with --heap-api on |
| 388 | `StrataTest/Transform/CounterFixtures/FreshObjectMapKey.core.st` | rejected | unknown (2 of 2) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 389 | `StrataTest/Transform/CounterFixtures/HiddenAlloc.core.st` | rejected (parse/type error) | error [--heap-api on] | not standalone | Strata rejects it: Exception: 1 error(s) reading <strata>/StrataTest/Transform/C |
| 390 | `StrataTest/Transform/CounterFixtures/InstallReplacement.core.st` | rejected | unknown (1 of 3) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 391 | `StrataTest/Transform/CounterFixtures/InstallReplacementFixed.core.st` | rejected | all pass (3) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 392 | `StrataTest/Transform/CounterFixtures/InstallSeats.core.st` | rejected | all pass (3) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 393 | `StrataTest/Transform/CounterFixtures/MixedFieldWrite.core.st` | rejected | unknown (1 of 2) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 394 | `StrataTest/Transform/CounterFixtures/ObjectCallFrame.core.st` | rejected | unknown (1 of 6) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 395 | `StrataTest/Transform/CounterFixtures/ObservableAllocationArray.core.st` | rejected | some fail (1 of 1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 396 | `StrataTest/Transform/CounterFixtures/ObservableAllocationWitness.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 397 | `StrataTest/Transform/CounterFixtures/OpaqueFrameFreshWrite.core.st` | rejected | unknown (1 of 1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 398 | `StrataTest/Transform/CounterFixtures/OpaqueFramePreservation.core.st` | rejected | all pass (6) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 399 | `StrataTest/Transform/CounterFixtures/OpenBundle.core.st` | rejected | unknown (1 of 4) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 400 | `StrataTest/Transform/CounterFixtures/OpenBundleFixed.core.st` | rejected | all pass (4) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 401 | `StrataTest/Transform/CounterFixtures/PolymorphicCall.core.st` | rejected | all pass (3) [--heap-api on --vcgen symexec] | heap API | Strata verifies it with --heap-api on |
| 402 | `StrataTest/Transform/CounterFixtures/QuantifiedFootprint.core.st` | rejected | error [--heap-api on] | not standalone | Strata rejects it, also with --heap-api on: QuantifiedFootprint.core.st((6, 0)-(10, 2)) heapWellFormed (footprint observations): missi |
| 403 | `StrataTest/Transform/CounterFixtures/QuantifiedFootprintCFG.core.st` | rejected | all pass (4) [--heap-api on --vcgen symexec] | heap API | Strata verifies it with --heap-api on |
| 404 | `StrataTest/Transform/CounterFixtures/ReferenceCardinality.core.st` | rejected | unknown (1 of 1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 405 | `StrataTest/Transform/CounterFixtures/Refresh.core.st` | rejected | error [--heap-api on] | not standalone | Strata rejects it, also with --heap-api on: Refresh.core.st((8, 0)-(15, 2)) heapWellFormed (one current heap): procedure refresh: a he |
| 406 | `StrataTest/Transform/CounterFixtures/RestoreOpaqueField.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 407 | `StrataTest/Transform/CounterFixtures/TwoObjects.core.st` | rejected | unknown (1 of 5) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 408 | `StrataTest/Transform/CounterFixtures/UnallocatedLocationEquality.core.st` | rejected | error [--heap-api on] | not standalone | Strata rejects it, also with --heap-api on: UnallocatedLocationEquality.core.st((8, 0)-(16, 2)) heapWellFormed (one current heap): pro |
| 409 | `StrataTest/Transform/CounterFixtures/UnionHiddenBit.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
| 410 | `StrataTest/Transform/CounterFixtures/UnionHiddenBitG.core.st` | rejected | all pass (1) [--heap-api on] | heap API | Strata verifies it with --heap-api on |
