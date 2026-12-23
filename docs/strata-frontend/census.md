# Steps 9, 14 and 15: census of unsupported constructs

Step 9 counted what the exporter refused. Since step 13 the exporter refuses nothing that Strata accepts, so step 14
counts what the plugin rejects instead: see [Step 14](#step-14-what-the-plugin-rejects). Step 15 supports lambdas and
function-typed values in the plugin; its census, at the end ([Step 15](#step-15-after-lambdas)), is the one to use when
choosing what Ultimate should support next.

Every construct the exporter refuses, in every program of the step-8 corpus that it refuses, not only the first one.
Since step 9, this is also the inventory of where the exporter breaks the design rule in `PLAN.md`, "Who supports
what": every program counted here is one that Strata accepts and the exporter refuses.

## Method

- **Census mode:** `strataToBoogie --all-unsupported <in.core.st>` (`Export.lean` `censusProgram`, `Driver.lean`
  `reportCensus`).
  - Each refused construct gets its own JSON diagnostic, and the export goes on with a default value in its place.
  - Nothing is written. Exit 4 if anything was found, otherwise 0.
  - Polymorphic procedures and lemmas are recorded and then left out of monomorphization, so the census does not
    look inside them. A call of one is reported as a call of an unknown procedure and counted for it.
  - A default value can cause follow-up entries: a type variable inside a parametric datatype, or an unknown
    variable for the bound variable of a lambda. `eval/census.py` drops them when their cause is in the same
    program.
  - Normal mode is unchanged. On all 2865 corpus programs, every exit code is the same as in step 8, and the 1660
    `.bpl` files and source maps are byte-identical.
- **Programs:** the 2609 programs of the step-8 corpus that `strata verify --type-check` accepts, 43 of them only with
  `--heap-api on`. Of these, 1660 are exported and 949 refused.
- **Checks:**
  - the census finds nothing in any of the 1660 exported programs;
  - for 948 of the 949 refused programs, its first entry is the exporter's diagnostic in normal mode. The remaining
    one differs only because step 8 stored the message cut short in its CSV;
  - no declaration had to be skipped.
- **Rerun:** `eval/census.py <strataToBoogie> <step-8 work dir> <out dir>` (about 80 s with 8 processes);
  `eval/census.py --analyze <out dir>` prints the tables again from `census.csv`.

## Results

761 of the 949 refused programs are blocked by one feature, 141 by two, 47 by three to five.

| Feature | Programs that use it | Blocked only by it | of them in the full set |
|---|---|---|---|
| strings, regular expressions | 213 | 154 | 22 |
| lambdas, function-typed values | 206 | 144 | 10 |
| sequences | 131 | 89 | 21 |
| parametric types and datatypes | 130 | 50 | 10 |
| `cover` | 128 | 90 | 17 |
| `rec` function applied to arguments that are not ground | 71 | 43 | 2 |
| polymorphic procedure | 70 | 59 | 1 |
| datatype quantifier that needs a witness | 49 | 8 | 3 |
| heap API | 43 | 43 | 35 |
| polymorphic function with generated lemmas | 37 | 6 | 0 |
| axiom or `distinct` after the first procedure | 37 | 25 | 4 |
| sets | 29 | 24 | 22 |
| polymorphic lemma | 20 | 16 | 1 |
| map operation | 20 | 1 | 1 |
| `rec` function: value at ground arguments not computed | 15 | 3 | 1 |
| top-level block command | 4 | 3 | 1 |
| `rec` function without parameters, body or verification | 2 | 2 | 0 |
| polymorphic function, other | 2 | 0 | 0 |
| polymorphic recursion | 2 | 0 | 0 |
| bit-vector conversion | 1 | 1 | 0 |
| `bv` applied to a type (one program of Strata's type tests) | 1 | 0 | 0 |

Greedy order: each round supports the feature that unblocks the most programs, given the earlier rounds.

| Round | Feature | Programs unblocked | Cumulative |
|---|---|---|---|
| 1 | strings, regular expressions | 154 | 154 |
| 2 | lambdas, function-typed values | 156 | 310 |
| 3 | `cover` | 110 | 420 |
| 4 | sequences | 117 | 537 |
| 5 | polymorphic procedure | 61 | 598 |
| 6 | parametric types and datatypes | 65 | 663 |
| 7 | `rec` function applied to arguments that are not ground | 54 | 717 |
| 8 | heap API | 43 | 760 |
| 9 | axiom or `distinct` after the first procedure | 37 | 797 |
| 10 | sets | 29 | 826 |
| 11 | datatype quantifier that needs a witness | 26 | 852 |
| 12 | polymorphic function with generated lemmas | 32 | 884 |

The most common pairs: `cover` + strings (17), sequences + strings (16), lambdas + strings (12), parametric types +
polymorphic function with generated lemmas (10), datatype quantifier + parametric types (9).

## What this means

- **Compared with step 8's first-feature counts:** strings, lambdas, sequences and `cover` matter more than step 8's
  table suggested. Parametric types rarely block a program alone (50 of 130).
- **The polymorphism group together** (parametric types, polymorphic procedures, lemmas and functions) blocks 131
  programs only by itself.
- **These counts measure the exporter's refusals.** By the design rule they all move to the plugin, so after that
  refactoring they become the list of what Ultimate does not support yet. Each later support step should be chosen by
  the number of programs it unblocks in Automizer, not only in the exporter.

## Step 14: what the plugin rejects

Since step 13 every program that Strata accepts is exported, and the plugin's `StrataSupportChecker` is the only place
that rejects. It reports every construct it rejects, not only the first, each as its own `UnsupportedSyntaxResult`
at a Strata range. This census counts them.

### Method

- **Programs:** the 2631 programs of the corpus that `strata verify --type-check` accepts (with `--heap-api on` where
  needed). 22 of them fail one of Strata's passes after the type check (termination checks, a `cfg`
  `loopInvariant`), as they do in `strata verify`; the exporter reports these as exit 1 and Ultimate as a
  `TypeErrorResult`. The remaining 2609 are all exported.
- **Run:** Ultimate with a toolchain that only prints Boogie, so that `StrataCoreSource` runs the exporter and the
  checker, and no verifier runs. Each `UnsupportedSyntaxResult` message is classified by
  `eval/plugin_census.py`, `FEATURES`; every message matched a feature.
- **Rerun:** `eval/plugin_census.py <strataToBoogie> <UAutomizer-linux> <step-8 work dir> <out dir> [jobs]` (about
  67 min with 7 processes); `eval/plugin_census.py --analyze <out dir>` prints the tables again from
  `plugin_census.csv`, which is committed as `eval/plugin_census.csv`.

### Results

| Outcome | Programs |
|---|---|
| accepted by the plugin: Ultimate verifies them | **1663 of 2609 (64 %)** |
| rejected by the plugin | 946 |
| Strata pass error (exit 1, as in `strata verify`) | 22 |

Against the exporter of step 8, 1659 programs are accepted by both, 945 rejected by both, and 5 differ:
- **4 newly accepted:** three programs with top-level block commands (`e_f5015ee333`, `e_1dc94fd3d1`,
  `e_eed5d239f9`) and one with `as_bv8` (`e_271689ec3a`), all supported since step 11.
- **1 newly rejected:** `e_dc85c8067c` (`TerminationCheckTests.lean`, `constLambdaEraseRecCall`). Its `rec` function
  `bad` is never applied. Step 8 declared it as an uninterpreted function and dropped its body. Since step 10 the
  exporter writes the body as a `{:strata_rec_def}` axiom, and the body contains a lambda. The plugin drops the axiom
  but still rejects the lifted lambda, because it rejects every `{:strata_lambda}` declaration, used or not. This is
  stricter than needed, and allowed by the design rule; dropping declarations that only dropped axioms use would
  accept it again.

642 of the 946 rejected programs are blocked by one feature, 191 by two, 62 by three, 51 by four to six.

| Feature | Programs that use it | Blocked only by it | of them in the full set |
|---|---|---|---|
| lambdas, function-typed values | 258 | 146 | 10 |
| strings | 221 | 108 | 13 |
| parametric types and datatypes | 173 | 46 | 10 |
| sequences | 133 | 87 | 21 |
| `cover` | 128 | 90 | 17 |
| datatype quantifier that needs a witness | 106 | 8 | 3 |
| polymorphic procedure | 71 | 43 | 0 |
| `rec` function applied to arguments that are not ground | 70 | 43 | 2 |
| regular expressions | 51 | 1 | 0 |
| axiom or `distinct` after the first procedure | 48 | 25 | 4 |
| polymorphic function | 37 | 0 | 0 |
| polymorphic lemma | 35 | 15 | 1 |
| quantifier over a type variable | 33 | 0 | 0 |
| sets | 29 | 24 | 22 |
| map operation other than `select`, `update`, `const` | 20 | 1 | 1 |
| `rec` function: value at ground arguments not computed | 19 | 3 | 1 |
| `rec` function without parameters, body or verification | 2 | 2 | 0 |
| other operator or literal of Strata's (`bv` applied to a type, in one of Strata's type tests) | 1 | 0 | 0 |

Greedy order: each round supports the feature that unblocks the most programs, given the earlier rounds.

| Round | Feature | Programs unblocked | Cumulative |
|---|---|---|---|
| 1 | lambdas, function-typed values | 146 | 146 |
| 2 | strings | 119 | 265 |
| 3 | sequences | 110 | 375 |
| 4 | `cover` | 115 | 490 |
| 5 | parametric types and datatypes | 58 | 548 |
| 6 | datatype quantifier that needs a witness | 58 | 606 |
| 7 | polymorphic procedure | 57 | 663 |
| 8 | `rec` function applied to arguments that are not ground | 55 | 718 |
| 9 | regular expressions | 51 | 769 |
| 10 | axiom or `distinct` after the first procedure | 44 | 813 |
| 11 | sets | 29 | 842 |
| 12 | polymorphic lemma | 21 | 863 |

The most common pairs: regular expressions + strings (45), sequences + strings (18), `cover` + strings (16),
lambdas + strings (11), polymorphic function + polymorphic procedure (11), datatype quantifier + parametric types (9),
lambdas + `rec` value not computed (8).

### What changed against step 9, and what it means

- **The heap API is no longer a feature of its own.** Since step 13 Strata elaborates the 43 heap-API programs into
  ordinary datatypes, functions and lambdas, and the plugin rejects those. Most of them use parametric datatypes,
  lambdas and datatype quantifiers, which is why these three counts grew (lambdas 206 → 258, parametric types 130 →
  173, datatype quantifiers 49 → 106).
- **Strings and regular expressions are counted apart.** Regular expressions almost never block alone (1 program);
  45 programs need exactly both.
- **Lambdas are now first.** Supporting function-typed values in Ultimate (for example through SMT-LIB arrays or
  defunctionalization of the lifted `$lambdaK` functions, which the exporter already writes) would unblock 146
  programs on its own.
- **Strings, sequences and `cover` follow** with 110 to 119 each in the greedy order. `cover` needs no new theory
  but a different kind of result: a reachability question per `cover`, not a safety check (not tried).
- **The polymorphism group together** (parametric types, polymorphic procedures, lemmas and functions, quantifiers
  over type variables) is still large but rarely alone.

## Step 15: after lambdas

The same census, rerun after step 15 (`LAMBDAS.md`), which accepts lambdas and function-typed values and rejects
instead each quantifier over a type that contains a function type. `eval/plugin_census.csv` is now the step-15
state; the step-14 state is in the history (`git show ea42c8c418:docs/strata-frontend/eval/plugin_census.csv`).
The run took about 115 min, longer than in step 14 because another census ran on the same machine; the census does
not depend on time.

### Results

| Outcome | Step 14 | Step 15 |
|---|---|---|
| accepted by the plugin: Ultimate verifies them | 1663 of 2609 (64 %) | **1777 of 2609 (68 %)** |
| rejected by the plugin | 946 | 832 |
| Strata pass error (exit 1, as in `strata verify`) | 22 | 22 (the same programs) |

- **114 newly accepted**, 5 of them in the full set, and no program changed in any other way. All 114 were blocked
  by lambdas alone in step 14. `e_dc85c8067c` is accepted again: the lambda in its dropped `rec` definition is now
  dropped as unused.
- **Of the 146 programs blocked by lambdas alone, 32 stay rejected,** for reasons that the plugin could not see
  before, because it stopped at the lambda:
  - 18 for a **quantifier over a function type** (new in step 15; for example `forall` over `(IntList -> int)` in
    `AbstractedLemmas.lean`, an abstracted call);
  - 14 for a **`rec` function applied to non-ground arguments** inside a lambda's body, which the plugin now checks
    like any function body (one program has both).
- **Of all 258 programs with lambdas,** 114 are accepted; the other 144 are rejected for other features, mostly
  parametric types (71), datatype quantifiers that need a witness (65), quantifiers over function types (36), `rec`
  applications (24) and strings (21).

| Feature | Programs that use it | Blocked only by it | of them in the full set |
|---|---|---|---|
| strings | 221 | 117 | 14 |
| parametric types and datatypes | 173 | 49 | 10 |
| sequences | 133 | 88 | 21 |
| cover | 128 | 92 | 17 |
| datatype quantifier that needs a witness | 106 | 8 | 3 |
| rec function applied to non-ground arguments | 88 | 57 | 2 |
| polymorphic procedure | 71 | 47 | 0 |
| regular expressions | 51 | 1 | 0 |
| axiom or distinct after the first procedure | 48 | 25 | 4 |
| polymorphic function | 37 | 0 | 0 |
| quantifier over a function type | 36 | 18 | 5 |
| polymorphic lemma | 35 | 15 | 1 |
| quantifier over a type variable | 33 | 0 | 0 |
| sets | 29 | 24 | 22 |
| map operation | 20 | 1 | 1 |
| rec function: value at ground arguments not computed | 19 | 3 | 1 |
| rec function without parameters, body or verification | 2 | 2 | 0 |
| other operator or literal of Strata's | 1 | 0 | 0 |

547 of the 832 rejected programs are blocked by one feature, 217 by two, 41 by three, 27 by four to six.

Greedy order (each round lifts the feature that unblocks the most programs not yet unblocked):

| Round | Lift | Programs unblocked | Cumulative |
|---|---|---|---|
| 1 | strings | 117 | 117 |
| 2 | sequences | 110 | 227 |
| 3 | cover | 115 | 342 |
| 4 | rec function applied to non-ground arguments | 63 | 405 |
| 5 | parametric types and datatypes | 58 | 463 |
| 6 | datatype quantifier that needs a witness | 60 | 523 |
| 7 | polymorphic procedure | 57 | 580 |
| 8 | regular expressions | 51 | 631 |
| 9 | axiom or distinct after the first procedure | 42 | 673 |
| 10 | sets | 29 | 702 |
| 11 | quantifier over a function type | 26 | 728 |
| 12 | polymorphic lemma | 21 | 749 |

### What it means

- **Strings, sequences and `cover` are next**, with 110 to 117 programs each in the greedy order.
- **Accepted is not verified.** Of the 114 newly accepted programs, Automizer decides 70 (66 as Strata does, 4 that
  Strata leaves unknown, no opposite verdict) and times out on 34, which keep a lambda definition (`LAMBDAS.md` §6,
  §8). Ground facts instead of the definitions would avoid those timeouts only under strong conditions
  (`LAMBDAS.md` §7 item 1: the form first proposed is unsound), and would unblock no further program.

## Step 16: the CFG route

The same 2,609 programs (2,631 that type-check) through the CFG route: Strata-fork `coreToCfg` writes cfg-smt JSON,
and `StrataCfgReader` reads it. The full report, with method and per-program results, is
`plans/strata-cfg-reader-census.md` on branch `strata-limitations`. The census after cover support is in
`plans/strata-cfg-reader-u6-report.md` on branch `strata-cfg-reader`.

### Results

| Outcome | Boogie route (step 15) | CFG route, 2026-12-21 (A0) | CFG route with `cover` (U8) |
|---|---|---|---|
| accepted | 1,777 of 2,609 (68 %) | 2,318 of 2,599 (89 %) | **2,428 of 2,599 (93 %)** |
| rejected | 832 | 281 | 171: 157 strings, 14 regular expressions |
| writer or Strata pass error (exit 1) | 22 | 32 | 32 |

- The 32 exit-1 programs of the writer are 22 Strata pass errors (as here), 8 programs with a label that Strata
  reserves (`$__callElimPre_`, `$__callElimAssume_`), and 2 that need polymorphic recursion.
- **Against the Boogie route (A0):** 1,769 accepted by both, and **549 accepted only by the CFG route**. 281 are
  rejected by both, all for strings, `cover` or regular expressions. The 8 with reserved labels are the only programs
  accepted here and not there.
- The 549 use mostly what this plugin rejects: parametric types (166), sequences (103), datatype quantifiers that
  need a witness (102), symbolic `rec` applications (81) and polymorphic procedures (69).
- **Verdicts:** on the 214 full-set programs that both routes accept, 199 have the same verdict and none is opposite
  (`strata-cfg-reader` U8). Wherever the CFG route depends on a construct without an exact encoding, the edge is
  marked `abstraction`, and a counterexample through it is reported as unknown.

### What it means

- On the CFG route, only strings and regular expressions are left as rejections. Broad support for them is planned in
  the session `strata-strings` (branch `strata-strings`).
- The limits of the CFG route are those of Strata's own SMT encoding. The writer bugs found while measuring this were
  fixed in Strata-fork `cfg-export`:
  - a dropped spurious-model marker;
  - a dropped dead `cover`, which gave a wrong SAFE;
  - definitions of recursive functions without per-constructor axioms, which gave a wrong UNSAFE (`083a1549`,
    `f24a1ca6`).

