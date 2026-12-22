# Loop invariants: cutting loops at their invariants

Branch `strata-loop-invariants` (task E). Plan: `plans/strata-loop-invariants.md`.

Four small loops with user-written invariants timed out in Automizer (60 s and 300 s) although Strata or jverify
proves them in seconds: Java `LoopSafe` and `GaussianSum` (jverify, `other-languages.md`), Solidity `loop_safe` and
`control_flow` (prelude pruned). This document says why, what the new option "Cut loops at their invariants" does,
why it cannot give a wrong verdict, and what it changes on the measured programs.

## 1. How a Strata loop reaches Automizer

- **Exporter.** `while (g) invariant I { B }` becomes the Boogie `while (g) invariant I; { B }` (`Export.lean`,
  `.loop`). The facts of the loop head (datatype facts) are assumed before the loop and at the end of the body; a
  `decreases m` becomes `$dec := m; assert $dec >= 0` at the start and `assert m < $dec` at the end of the body.
  A `@[loopInvariant]` of a CFG block becomes an `assert` at the block start (no `while`, so nothing to cut).
- **Ultimate.** `UnstructureCode` (Boogie preprocessor) makes each invariant an `assert` at the loop head (a free one
  an `assume`); the ICFG builder gives it an error location of type `LOOP_INVARIANT_VIOLATION`. So the invariant is
  checked at every visit of the loop head and assumed after the check. Nothing else uses it: no setting of
  TraceAbstraction, the ICFG builder or the Boogie preprocessor takes loop invariants as predicates or cut points
  (searched the preference initializers for "invariant"; `TraceAbstraction/.../InvariantChecker.java`, which checks a
  given annotation, is not called anywhere).

## 2. Why Automizer found no proof

The loops are iterated. To prove the invariant check at the loop head, Automizer must find an inductive predicate
there by itself. With `AutomizerBpl.epf` (refinement strategy `FIXED_PREFERENCES`: forward predicates with z3) the
interpolants are the exact states of each unrolling (`i == 1 && s == 2`, then `i == 2 && s == 4`, ...), never
`i <= n`: the CEGAR loop of `LoopSafe` ran 63 iterations with traces through 13 loop iterations before the 120 s
timeout, the interpolant sequences growing by one per round.

Other settings separate a setting problem from a missing feature (120 s, load 17-37 on 8 cores, so only the
verdicts count):

| Program | `AutomizerBpl.epf` | `AutomizerBpl-FPandBP.epf` | `Trace refinement strategy=CAMEL` |
|---|---|---|---|
| Java `LoopSafe` | TIMEOUT | TIMEOUT | SAFE (25 iterations, 28.6 s) |
| Java `GaussianSum` | TIMEOUT | - | TIMEOUT |
| Solidity `loop_safe` | TIMEOUT | - | SAFE (3 iterations, 6.2 s) |
| Solidity `control_flow` | TIMEOUT | - | SAFE (10 iterations, 9.5 s) |

CAMEL starts with Craig interpolation by SMTInterpol, which generalises (`i <= n`). So three of the four are a
setting problem. `GaussianSum` needs the nonlinear invariant `s == i*(i+1)/2` (and `n <= 65535` for the range check
`s + i <= 2^31-1`), which no interpolation procedure of Automizer finds: that one needs the user's invariant.

## 3. The option

Preference of the Strata Core parser: **"Cut loops at their invariants"** (default `false`). Settings file with the
option: `trunk/examples/programs/regression/strata/loopcut/AutomizerBpl-CutLoops.epf` (= `AutomizerBpl-Strata.epf`
plus the option). With it, `StrataLoopCutter` rewrites every `while` that has a checked invariant, after the
locations have been moved to Strata (so the copies carry Strata locations and the messages of the invariant's check):

```
assert I;                                    // "loop invariant X ... on entry to the loop"
if (g) {                                     // not entered: the loop ends with the state unchanged
  havoc M;                                   // annotated Overapprox("the loop cut at its invariants")
  assume I;
  while (g) { B; assert I; assume false; }   // "loop invariant X ... after an iteration of the loop that
}                                            //  starts in an arbitrary state satisfying its invariants"
```

`M` are the variables the body may modify: targets of assignments (the root variable of a map update), of `havoc`,
call results, and the globals in the `modifies` clauses of called procedures, through nested `if`s and inner loops
(cut before the outer one). This is what `strata verify` does (Strata reports the two checks as "entry" and
"maintenance"; its loop elimination, `Strata/Transform/LoopElim.lean`, also havocs only when the guard holds on entry).
The `if (g)` matters: without it, the first version of the cut gave UNKNOWN for Solidity `control_flow`, whose
postcondition `n == 0 ==> found == false` needs that a loop that is not entered leaves `found` unchanged, and for
`LoopUnsafe` and Solidity `loop_unsafe`, whose real violations need zero iterations. The rewritten `while` keeps `exit`
(a `goto` out of the loop) and `break` meaningful. Free invariants (the exporter writes none) are assumed on entry and
after the havoc, as Ultimate does at every visit of the loop head.

### Why it cannot give a wrong verdict

- **SAFE.** If every assertion of the cut program holds, each invariant holds on entry and after one iteration from
  any state that satisfies it, i.e., it is inductive; so it holds at every visit of the loop head in the original
  program. If the guard fails on entry, the original program leaves the loop at once, as the cut program does without
  havoc. If it holds, every later state of the original program at the loop head is one of the states the havoc
  allows. The cut program checks everything the original checks (the body's assertions, the invariants, the code
  after the loop), so the original program is safe.
- **UNSAFE.** A counterexample that passes the havoc of a cut may not exist in the original program (the invariant
  may be too weak, or true but not inductive). The havoc carries an `Overapprox` annotation; TraceAbstraction reports
  a feasible trace through it as `UnprovableResult` ("Reason: overapproximation of the loop cut at its invariants at
  line N"), i.e., unknown, the mechanism of `regression/bpl/toolDirectives/Overapproximation.bpl`. A counterexample
  that passes no havoc is a trace of the original program: the code before each cut loop is unchanged, the
  `assert I` on entry is the check at the first visit of the loop head, and a loop whose guard fails on entry is left
  with the state unchanged, as in the original program.
- **Stop after the first violation.** A counterexample through a cut is no violation: Automizer goes on after it,
  also with `Stop after first violation was found` (the default), and stops at the first real violation
  (regressions `cut_real_violation_first`, `cut_real_violation_later`). Until task H fixed this in TraceAbstraction,
  it stopped at a counterexample through a cut, and `AutomizerBpl-CutLoops.epf` turned the option off.
- **Rejected with an exception** (exporter error, never silently degraded): a `goto` from outside a cut loop into
  its body (it would bypass the havoc), a labelled `break` from the body to a statement outside it, a called
  procedure without declaration, a global in a callee's `modifies` clause that a local of the caller shadows, and
  statements the exporter never writes (fork, join, a loop with invariants inside `atomic`). Ultimate's type checker
  ensures that a procedure modifies only the globals of its `modifies` clause, also through its callees.

What the option costs: a real violation that needs the loop to be executed (after it, inside it, or a non-inductive
invariant that fails at the second visit) becomes UNKNOWN, as it is unknown or failed in Strata, which also cuts the
loop. Loops without invariants, and loops with free invariants only, are executed as before.

## 4. Measurements

Tool: the step-15 Automizer (`UAutomizer-head15`, with the FunctionInliner fix) with the plugin of this branch
patched in; "before" is the same tool with the plugin of 188318020d. "Cut" is `AutomizerBpl-CutLoops.epf`, "before"
`AutomizerBpl.epf`. Timeouts 60 s unless stated. The machine (8 cores) was shared with other sessions: the load
average was 20-40 during all runs, so the times say little; every timeout was rerun at least once, with a longer
timeout where the table says so.

### The four loops

| Program | Strata / jverify | before, 60 s | before, 300 s | cut, 60 s | cut, 300 s |
|---|---|---|---|---|---|
| Java `LoopSafe` | verified | TIMEOUT | TIMEOUT (83 iterations, loop unrolled 18 times) | **SAFE** (13.5 s; 14.7 s) | |
| Java `GaussianSum` | verified | TIMEOUT | TIMEOUT (74 iterations, unrolled 15 times) | TIMEOUT (twice) | **SAFE** (124 s, load 25) |
| Solidity `loop_safe` | all pass | TIMEOUT (twice) | TIMEOUT at 120 s | **SAFE** (3.4 s) | |
| Solidity `control_flow` | all pass | TIMEOUT (twice) | TIMEOUT at 120 s | **SAFE** (6.0 s) | |

`GaussianSum` with the cut is a set of straight-line checks, but they contain jverify's `$divT(i * (i + 1), 2)`
(truncating division, defined with `abs` and `if`), and z3 needs long for the nonlinear queries of the interpolants and
of the Hoare triple checks (the run is busy in the solver, "while executing Executor"); CAMEL, FPandBP and backward
predicates did not help within 120 s. The same loop with the invariant written as `2 * s == i * (i + 1)` (regression
`cut_gauss`) is SAFE in 7 s.

### All Java, Solidity, Python and Laurel Core files with a loop

18 files (Java as written, the others with the prelude pruned, as in `other-languages.md` and `python.md`).
Strata's verdict from `eval/frontends*.csv`.

| Program | invariants | Strata | before | cut | CAMEL, no cut |
|---|---|---|---|---|---|
| Java `LoopSafe` | 2 | verified | TIMEOUT | **SAFE** | SAFE |
| Java `LoopUnsafe` | 2 | 1 error | UNSAFE | UNSAFE (n = 0: zero iterations) | UNSAFE |
| Java `GaussianSum` | 2 | verified | TIMEOUT | TIMEOUT (SAFE at 300 s) | TIMEOUT |
| Solidity `loop_safe` | 1 | all pass | TIMEOUT | **SAFE** | SAFE |
| Solidity `loop_unsafe` | 1 | 1 unknown | UNSAFE | UNSAFE (n = 0: zero iterations) | UNSAFE |
| Solidity `control_flow` | 2 | all pass | TIMEOUT | **SAFE** | SAFE |
| Solidity `do_while_break` | 0 | all pass | SAFE | SAFE | SAFE |
| Solidity `incr_decr` | 0 | 2 fail | UNKNOWN | UNKNOWN | UNKNOWN |
| Solidity `loop_conditions` | 0 | 3 fail | UNKNOWN | UNKNOWN | UNKNOWN |
| Solidity `ignored_annotations`, `loop_invariant` | 2, 1 | all pass; 2 unknown | rejected | rejected | rejected |
| Laurel `loop_invariant_safe` | 1 | all pass | SAFE | SAFE | SAFE |
| Laurel `loop_safe`, `loop_unsafe` | 0 | 1 unknown each | SAFE, UNSAFE | SAFE, UNSAFE | SAFE, UNSAFE |
| Laurel `test_strings_loop`; Python `loop_safe`, `loop_unsafe`, `test_loops` | 1; 0 | unknown / inconclusive | rejected | rejected | rejected |

Summary: rejected 6 / SAFE 3 / UNSAFE 3 / UNKNOWN 2 / TIMEOUT 4 before; rejected 6 / SAFE 6 / UNSAFE 3 / UNKNOWN 2 /
TIMEOUT 1 with the cut; no ERROR. No verdict is opposite to Strata's: Strata fails no check of a program that is SAFE
(it verifies all of them but Laurel `loop_safe`, unknown on one check of a loop without invariant, SAFE before as
well), and the three UNSAFE are real traces that pass no cut (Java `LoopUnsafe`: `n = 0`,
`result = 0 != 2 * 0 + 1`; Solidity `loop_unsafe`: `n = 0`, `s = 0 != 2 * 0 + 1`; Laurel `loop_unsafe` has no
invariant). Strata says unknown for Solidity `loop_unsafe` because it reports a failure after a cut loop as unknown.
`incr_decr` and `loop_conditions`, ERROR in `other-languages.md`, are UNKNOWN with this tool before and after (no
invariant, not affected).

The first version of the cut (without `if (g)`) gave UNKNOWN for `control_flow`, `LoopUnsafe` and `loop_unsafe`
(section 3). The last column is `AutomizerBpl.epf` with `Trace refinement strategy=CAMEL` and the loops executed:
the same verdicts as the cut except `GaussianSum` (CAMEL on the regression folder was not measured).

### Regression folder

`regression/strata`, 131 files plus the 12 of `loopcut/`:

| Run | Result |
|---|---|
| before (`AutomizerBpl.epf`) | 55 SAFE, 42 UNSAFE, 4 syntax error, 30 rejected: every file as its first line says, every `//#Result` text found |
| this branch, option off (`AutomizerBpl.epf`) | the same verdict for each of the 131 files (measured with the first version of the cut; with the option off the cutter is not called) |
| this branch, cut (`AutomizerBpl-CutLoops.epf`) on all 131 files | 128 the same; `results_inout_trace`, `results_measure`, `s31a_uninit_in_loop` UNSAFE -> unknown (their violations need the loop executed; Strata says unknown for all three). `LoopSimple` stays SAFE |
| `loopcut/` with `AutomizerBpl-CutLoops.epf` | all 12 as their first line says (4 SAFE, 3 UNSAFE, 5 unknown), with their `//#Result` texts |
| `loopcut/` with `AutomizerBpl.epf` (loops executed) | `cut_gauss` TIMEOUT, `cut_weak_invariant` SAFE, the other unknown ones UNSAFE (`.testignore`); the rest as their first line says |

The runs above are scripts over the same settings files that check the first line and the `//#Result` texts as
`StrataRegressionTestSuite` does; the JUnit suite itself (with the new `//#Unknown` support) was compiled but not run,
since that needs a Tycho build.

## 5. Not done

- **Invariants as hints** (seed predicates of the abstraction, keeping Ultimate's semantics, so that no verdict can
  change). It needs a new refinement module in TraceAbstraction that proposes the user's invariant (conjoined with
  facts such as the precondition `n <= 65535`, which is not part of the invariant) as interpolants at the loop head.
  Not implemented; the cut covers the case where the user's invariant is inductive.
- **A portfolio** (cut first, execute the loop if the cut gives unknown) needs two Automizer runs; the driver
  (`eval/frontends.py`) could do it.
- **CAMEL** as the default refinement strategy of the Strata settings proves three of the four loops without the
  cut, and gave the cut's verdicts on all 18 loop programs but `GaussianSum` (section 4). Changing `AutomizerBpl.epf`
  affects every regression and the other sessions' measurements, so it is left as a recommendation; it should first
  be measured on the regression folder. The cut and CAMEL combine (the cut epf plus CAMEL did not prove
  `GaussianSum` within 120 s either).
- **CFG bodies**: a `@[loopInvariant]` of a block is an `assert` at the block start; such loops are not cut.
