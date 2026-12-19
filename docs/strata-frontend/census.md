# Step 9: census of unsupported constructs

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
