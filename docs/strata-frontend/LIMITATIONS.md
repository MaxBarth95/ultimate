# Strata Core frontend for Ultimate Automizer: limitations and design choices

This document is for two readers: someone deciding whether to run Automizer on their Strata Core programs (`.core.st`),
and whoever maintains the frontend. It describes the state after step 14 of `PLAN.md`. Where a number is marked "step 8", it was measured then, and
step 14 found it unchanged unless stated (eval, "Step 14"). Every entry gives a reason and
points to evidence.

**Where the evidence is.**
- *Golden test* `X`: `trunk/source/StrataToBoogie/tests/X.core.st`, with the expected exporter output in
  `tests/expected/`. Run them with `tests/run_tests.sh`.
- *Regression* `x`: `trunk/examples/programs/regression/strata/x.core.st`. Line 1 holds the expected verdict, and the
  header comment gives `strata verify`'s verdict.
- *eval*: `docs/strata-frontend/evaluation.md`; the per-program data is in `eval/results.csv`.
- *Exporter README* and *plugin README*: `trunk/source/StrataToBoogie/README.md` and
  `trunk/source/StrataCoreParser/README.md`.
- *Study* S1-S7, E1-E5, U1-U4: section 5 of `strata-study/STUDY-RESULTS.md`, which is outside this repository. C1-C5
  are in the study's `04-comparison.md` (the list in STUDY-RESULTS §5.4 has no numbers).

The two parts of the frontend:
- `strataToBoogie`, a Lean exporter. It turns `.core.st` into `.bpl` plus a source map `.bpl.map.json`.
- `StrataCoreParser`, an Ultimate source plugin. It runs the exporter, parses the Boogie, and moves locations, messages
  and counterexamples back to Strata terms.

---

## 1. Guarantee and its scope

### 1.1 What a verdict is

| | Automizer, through this frontend | `strata verify` |
|---|---|---|
| Unit | the whole program. Every procedure with a body is an entry point, with its `requires` assumed (library mode) | each obligation, inside each procedure on its own |
| Answers | **SAFE**: every check holds in every execution. **UNSAFE**: with `AutomizerBpl.epf`, a feasible trace to the *first* violated check, the other checks are `NotAnalyzedResult`; with `AutomizerBpl-Strata.epf`, a feasible trace to each violated check, and every other check holds or is unknown. Otherwise TIMEOUT, UNKNOWN or ERROR | per obligation: pass ✅, fail ❌, unknown ❓ |
| Rejected input | `UnsupportedSyntaxResult` from the plugin, for what Ultimate does not support; or Strata's own syntax, type or pass error (exporter exit 1). This is not a verdict | parse, type or pass error |

The evaluation summarises Strata per program as `all pass`, `some fail` (at least one ❌), `unknown` or `error`
(eval, "Method").

### 1.2 Principle: reject rather than risk a wrong verdict

A **false SAFE** is a SAFE although some execution violates a check. A **false UNSAFE** is a counterexample that no
real execution has. Both are measured against Strata's *execution* semantics, in which calls run the callee's body
and loops are iterated (study §6). That is the meaning `PLAN.md` chose ("Decisions"). It differs from
`strata verify`'s modular checks (§2).

When a construct could produce either kind of wrong verdict, it is rejected: since step 13 by the plugin, with an
`UnsupportedSyntaxResult` at a Strata range; before, by the exporter with exit 4.
It does not translate the construct approximately. The cost of this is coverage (§3, §6).

**Since step 9, the plugin rejects, not the exporter.** By the design rule in `PLAN.md`, "Who supports what", the
exporter exports everything Strata supports, and only the plugin rejects what Ultimate does not support. The principle
above stays, but moves to the plugin. Steps 10 to 13 made that change, and step 14 measured it; where this document
says the exporter rejects, read "the exporter or, since the step named, the plugin".
- **Step 10** moved into the plugin (`StrataSupportChecker`): the axiom scope rule (§3.1), the datatype witness
  rule (§4.4), and the `rec` rules (§4.5: symbolic applications, values not computed, `rec` functions unverified,
  without parameters or without a body). The exporter now writes `rec` definitions; the plugin drops them, and the
  rank hypotheses of termination lemmas, before Ultimate sees the program. On the 1660 programs exported in step 8,
  Ultimate gets the same Boogie as before (step 10 in `PLAN.md`).
- **Step 11** moved into the plugin: polymorphic procedures, lemmas and functions, types and datatypes with
  parameters (written as Boogie type parameters), and `cover` (written as a marked `assume true`). The exporter now
  writes top-level block commands, as procedures `$block1`, and `bvN.toInt` and `as_bvN`; Ultimate verifies these
  (`as_bvN` through a quantified axiom, which can make Ultimate time out).
- **Step 12** moved into the plugin: strings, regular expressions, sequences, sets and the map operations other than
  `select`, `update` and `const`. The exporter writes Strata's own types, operators and literals as marked
  uninterpreted declarations that name them exactly (`{:strata_type}`, `{:strata_op}`, `{:strata_string}`,
  `{:strata_literal}`); the plugin rejects them.
- **Step 13** moved into the plugin: lambdas and function-typed values, lifted to marked functions
  (`{:strata_lambda}`, `{:strata_apply}`, type `arrow`). Heap-API programs are elaborated by Strata as with
  `--heap-api on` and exported; Strata's heap well-formedness errors are exit 1. Since step 13 the exporter refuses
  nothing on the corpus.
- **Step 14** measured the result. The exporter exports all 2609 corpus programs that Strata accepts, and refuses
  none. The plugin accepts 1663 of them and rejects 946. Automizer's verdicts on the full set are those of step 8,
  with the same reported checks; no wrong verdict was found (eval, "Step 14"; `census.md`, step 14).
- **Step 15** supports lambdas and function-typed values in the plugin, with Strata's encoding (`LAMBDAS.md`), and
  rejects instead quantifiers over function types. The plugin accepts 1777 of the 2609 programs.
- **Over-approximation** (branch `strata-overapprox`, `OVERAPPROX.md`): strings, `rec` functions applied to non-ground
  arguments, and axioms whose datatype quantifier the witness rule rejects are no longer rejected but
  over-approximated, and every place where that could matter is flagged, so that a counterexample through it is
  UNKNOWN, not UNSAFE. The principle above holds: the over-approximation keeps every real execution. The rows of
  these constructs in §3.1 apply with the preference `Over-approximate unsupported constructs` off.
- **Function-typed variables that are only applied** (branch `strata-rec-function-params`,
  `rec-function-params.md`): a quantified `f : A -> B` that occurs only as `f(t_i)`, with arguments that do not depend
  on variables bound inside its quantifier, is replaced by one variable per distinct argument (Ackermann's reduction;
  removed if unused). This is an equivalence where a function type denotes all functions, so no verdict changes
  meaning; it applies only where the new variables have built-in types. It lets the termination lemmas of
  Strata-Python's `List_map` and `List_filter` through, which had rejected all 49 Python programs.

### 1.3 How firm each part is

Nothing here is a machine-checked proof. Each claim is tested, argued in writing, or measured on Strata's corpus:

| Claim | Status | Evidence |
|---|---|---|
| Each construct is translated with Strata's meaning | tested: 71 golden tests and 130 regression files with stated verdicts. After step 15, `StrataRegressionTestSuite`: 260 run, 1 failure (`LoopSimple` times out with assertions on, as with the plugin of step 14, §5.2) | golden tests; regressions; PLAN steps 1-6, 15 |
| The exporter exports exactly the programs that Strata accepts | by construction: Strata's own parser, type checker and passes run as Lean functions, and since step 13 nothing else refuses. Corpus (step 14): 2609 of 2609 exported, 0 exit 4, 0 type errors on programs Strata accepts | `Driver.lean` `run`; eval "Summary" |
| Datatype facts are true for real values | argued: each fact holds in the term algebra, with tag = constructor index and size = height | exporter README "Step 6", "Soundness" |
| The datatype witness/polarity rule (§4.4) closes the gaps the facts leave | argued, and the rule is syntactic. The only gap known before step 8 (`dt_assume_vacuous`) is now rejected (`PluginDatatypeAssumeVacuous`). Accepting `exists` in an assumption rests on a duality argument | exporter README "Quantifiers that need a witness"; `Export.lean` `checkWitnesses` |
| Ground values of `rec` functions are right | argued: they come from Strata's own evaluator (`LExpr.evalCounted`), which Strata's verifier also uses to simplify obligations. Correctness depends on that evaluator | exporter README "Step 8"; `RecGround`, `rec_ground_wrong` |
| No axiom is written where a `rec` precondition is false | argued: Strata's value there is the uninterpreted `f$unguarded(c)` | `RecRequires` |
| Dropping the rank hypotheses of structural termination lemmas is sound | argued: dropping a hypothesis can only make a lemma harder to prove, and the facts about `D$size` are instances of Strata's rank axioms. "Complete enough" is argued too, with one negative test | exporter README "Termination and well-formedness lemmas"; `rec_terminates_structural_wrong` |
| Dropping a trigger keeps the meaning | true, since triggers only guide the solver. The effect on solver performance was not measured | exporter README "Quantifiers" |
| Function types and lambdas keep Strata's meaning (step 15) | argued: maps for function types, Strata's own lifted definitions; beta-reduction and dropping unused definitions keep every consequence | `LAMBDAS.md` §5.1; `lambda_*` |
| A counterexample with lambda definitions present is real (step 15) | argued, not proved: a model extends to all functions when no quantifier ranges over a function type, which the plugin rejects except in the definitions themselves. Not exercised by the measurements: every UNSAFE there comes from a quantifier-free query | `LAMBDAS.md` §5.3; `unsupported_lambda_quant` |
| Over-approximated strings, symbolic `rec` applications and datatype axioms keep SAFE sound, and a counterexample that could depend on them is UNKNOWN | argued: each change keeps every real execution; a counterexample without a flagged statement mentions none of them and no axiom that was changed | `OVERAPPROX.md` "Soundness"; `overapprox_*` |
| Dropping `loopInvariant`s of unreachable CFG blocks is sound | argued: no execution reaches the block. Strata's `cfgLoopElim` does the same | `CfgDeadInvariant` |
| No wrong verdict on Strata's corpus | measured: 214 programs that the plugin accepts (213 in step 8). No opposite verdicts, and every UNSAFE names a check that Strata fails, with the same label | eval "Summary", "Disagreements" |
| Ultimate's Boogie frontend behaves as the study found | re-measured on this branch: 133 of 133 probe runs match | `docs/strata-frontend/probe-rerun.md` |

**Not guaranteed:**
- agreement with `strata verify`'s modular verdicts (§2);
- termination and timeouts (§5.2);
- Ultimate's own correctness beyond the probes.

---

## 2. Execution semantics against modular semantics

| Aspect | Automizer (exporter) | `strata verify` | Effect on verdicts | Evidence |
|---|---|---|---|---|
| Calls | enter the callee's body | replaced by the callee's contract | SAFE where Strata says unknown (weak contract) | `s06a_body_callee`; eval (a) |
| `opaque` procedure | callers see only its contract (`P`). The body is checked as `P$body` | the same | same verdict | `Opaque`, `OpaqueBodyWrong`, `s06a_opaque_callee` |
| Bodyless procedure | contract only | the same | same verdict | `s06a_bodyless_callee` |
| Loops | iterated. Invariants are checked at each iteration, not used to cut the loop | cut at the invariants | UNSAFE (a real trace) where Strata says unknown | `s31a_uninit_in_loop`, `dt_list_wrong`; eval (a) `Loops.lean#1,#6,#7`, `EqualitySimplification.lean#54` |
| `decreases` of a loop | `assert` at the start and at the end of the body | checked at the cut | the same as Loops | `results_measure` |
| Body contradicts its own `free ensures` | the path ends inside the body, so code after the call is unreachable | uses the contract | SAFE where Strata says unknown | eval (a) `FreeRequireEnsure.lean#1`, `CounterexampleWorkBudgetTest.lean#29` |
| Assertions | assumed after they are checked (Boogie's `assert`). `AutomizerBpl.epf` stops at the first violation; `AutomizerBpl-Strata.epf` (`Stop after first violation was found = false`) reports every violation | each obligation separately, without assuming the earlier ones | with `AutomizerBpl.epf` only the first violation is reported. With `AutomizerBpl-Strata.epf`, a check that fails only after an earlier violated check holds in Automizer and fails in Strata (9 checks in 3 of 61 UNSAFE programs) | study §5.5; eval "All violations" |
| Lemmas | proved as `procedure lemma$L`, never assumed | proved, not assumed later | same verdict | `s_lemma`, `s_lemma_valid` (study S6) |
| Axiom scope | global in Boogie; since task C an axiom after a procedure or lemma is guarded and assumed only in later procedures (`AXIOM-SCOPE.md`) | only declarations after the axiom | same verdict; a call from an earlier procedure to a later body across such an axiom is rejected (§3) | `late_axiom_*`, `late_distinct_*` (study S1) |
| Maps | extensional | extensional only with `--use-array-theory` | SAFE where Strata says unknown | `s37a_map_ext`; eval (a) `Map.lean#2` |
| CFG bodies | accepted | the default `--vcgen wp` refuses them; `symexec` accepts them | none | eval "Method" |

Opposite verdicts (Automizer SAFE where Strata fails, or UNSAFE where all pass) did not occur on the corpus. The
construction does not exclude them where Strata fails a claim that holds in every execution. Two examples: a true but
non-inductive invariant, and the true claims that Strata fails without `--cel-mode gating` (study §6). This was not
verified with a test.

**Option: loops cut at their invariants.** With the Strata parser's preference "Cut loops at their invariants"
(`loopcut/AutomizerBpl-CutLoops.epf`), a loop with a checked invariant is verified as Strata does: the invariant is
checked on entry and after one iteration from an arbitrary state that satisfies it. A counterexample through the cut
is reported as unknown (an `Overapprox` mark): SAFE needs inductive invariants, and UNSAFE needs a trace that passes
no cut, i.e., a trace of the program. The option turns UNSAFE into unknown where the violation needs the loop to be
executed (Strata says unknown or fail there too), and proves loops whose invariant Automizer does not find itself
(`LOOP-INVARIANTS.md`).

---

## 3. Unsupported constructs

### 3.1 Rejected by the plugin (`UnsupportedSyntaxResult` at the Strata range)

Since step 13 the exporter exports every program that Strata accepts, and `StrataSupportChecker` in the plugin
rejects what Ultimate does not support. It reports every such construct in a program, each as its own
`UnsupportedSyntaxResult`. "Corpus" is the number of the 2609 exported corpus programs that use the construct, and,
in brackets, how many are blocked by it alone (`census.md`, step 15). The constructs moved from the exporter to the
plugin in steps 10 to 13; step 15 supports lambdas and function-typed values instead of rejecting them; their golden tests are called `Plugin*` (they check what the exporter writes), and the
regression files `unsupported_*` check the plugin's rejection.

| Construct | Reason | Evidence | Corpus |
|---|---|---|---|
| strings | no Boogie syntax in Ultimate (C4) | `PluginString`, `PluginStrings` | 221 (117) |
| datatypes and type declarations with type parameters | Ultimate throws on type parameters (C1) | `PluginDatatypeParams`, `PluginTypeParams` | 173 (49) |
| sequences | no syntax (C4) | `PluginSequence` | 133 (88) |
| `cover` | dropping it, or turning it into `assert`, gives wrong verdicts (S7) | `PluginCover` | 128 (92) |
| datatype quantifier that needs a witness (§4.4) | false UNSAFE | `PluginDatatypeExists*`, `PluginDatatypeNotForall`, `PluginDatatypeForall*`, `PluginDatatypeAssumeVacuous`, `PluginDatatypeQuantInFunction`, `PluginDatatypeNotExistsFreeRequires` | 106 (8) |
| quantifier over another type whose body keeps a datatype term of its variable, in the same positions (§4.4; `datatype-terms.md`) | false UNSAFE | `unsupported_dt_term_*` | 77 (0) |
| datatype term in a lambda's body; function type with a datatype result in a program that applies function values (`datatype-terms.md`) | the exporter writes no facts there: false UNSAFE | `unsupported_lambda_datatype_*`, `unsupported_function_value_datatype` | 74 (0) |
| polymorphic procedure (also a call of one, or a local of polymorphic type) | Ultimate throws on type parameters (C1) | `PluginPolyProc` (study s07) | 71 (47) |
| `rec` function applied to non-ground arguments | the uninterpreted function could take values the real one never takes, which risks a false UNSAFE (§4.5) | `PluginRecSymbolic`, `PluginRecSymbolicFunction` | 88 (57) |
| regular expressions | no syntax (C4) | `PluginStrings` | 51 (1) |
| call from a procedure to a later procedure with a body across an axiom or `distinct` that follows the caller (until task C: every axiom or `distinct` after the first procedure or lemma, 48 (25); now scoped, `AXIOM-SCOPE.md`) | Ultimate runs the callee's body, whose `assume` of the axiom would hold in the caller's executions; Strata uses the callee's contract (S1) | `unsupported_axiom_call_across` | 0 (0); of the 48 programs the scope rule rejected before, 24 now get a verdict and 1 an Ultimate error (`AXIOM-SCOPE.md`) |
| polymorphic function | Ultimate throws on type parameters (C1) | `StrataSupportChecker` `checkPolymorphism` | 37 (0) |
| quantifier over a type that contains a function type (directly, in a map or type argument, or through a datatype field), except in a lambda's own definition, and except a variable `f : A -> B` that is only applied, to arguments that do not depend on inner bound variables, with `B` (and, for two or more arguments, `A`) a built-in type, which is eliminated exactly (`rec-function-params.md`) | a solver's model may contain only some of the functions, which risks a false UNSAFE; Strata reports such models as unknown (`LAMBDAS.md` §5.3) | `unsupported_lambda_quant` | 36 (18) |
| polymorphic lemma | as for polymorphic procedures | `PluginPolyLemma` | 35 (15) |
| quantifier over a type variable | as for polymorphic functions | `checkPolymorphism` | 33 (0) |
| sets | no syntax (C4) | `PluginSet` | 29 (24) |
| map operation other than `select`, `update`, `const` | no counterpart in Ultimate's Boogie | eval table | 20 (1) |
| `rec` value not computed: more than 1,000,000 steps or 20,000 nested calls, evaluation stuck (an uninterpreted function, a failing inner precondition), or a precondition that cannot be decided | without a value, the application would be symbolic | `PluginRecFuel` (`fib(40)`), `PluginRecStuck` | 19 (3) |
| `rec` function without parameters, marked unverified, or without a body | no ground application can be evaluated. An unverified one may have no model, and Strata's verdicts would then hold vacuously | golden `PluginRecNoParams`. `unverified` has no syntax in `.core.st` (Strata sets it only through its API, `FuncAttr.unverified`), so that case cannot be reached from a file | 2 (2) |
| other operator or literal of Strata's without a Boogie counterpart | no counterpart | `checkOpaque` | 1 (0) |

**Only what the program reaches** (branch `strata-prune-quantifiers`, `pruning.md`): the plugin first drops the
declarations no procedure with a check reaches (axioms that mention nothing reached included), so a front end's
prelude no longer blocks a program that does not use the unsupported part. The one assumption is that the dropped
axioms have a model; the plugin reports it as an info result when it drops one. Quantifiers over non-recursive
datatypes are expanded into their constructors where the result is exact, and functions whose body quantifies over a
datatype are inlined, so the witness rule (§4.4) judges each such quantifier where it is used.

**Stricter than needed, until step 14:** the plugin rejected every marked declaration, also one that only a dropped
axiom uses: a lambda in the body of a `rec` function that is never applied (`e_dc85c8067c`). Since step 15 an unused
lambda is dropped, and the program is accepted again.

**Supported since the table of step 8:** top-level block commands, `bvN.toInt` and `as_bvN` (step 11; `TopLevelBlock`,
`BvConversions`), and the heap API, which the exporter reads as `strata verify --heap-api on` does (step 13;
`PluginHeapApi`, `HeapWellFormed`). Heap-API programs are then rejected or accepted by the plugin for the constructs
Strata's elaboration produces.

**Exporter exit 4** remains only for what `strata verify` refuses as well, a `spec separation(h)` contract, and for
defensive cases not expected after Strata's type check (`bv0`, unknown bit-vector widths, a quantifier without a type,
an unknown function, two constructors with the same field name, `exit`/`goto` to an unknown target; `Export.lean`, no
test). No corpus program gets it.

### 3.2 Exit 1 that is not Strata's own error

None is known. On the corpus (step 14) there are 0 parse or type errors on programs that Strata accepts (eval,
"Step 14"). Two such cases existed before step 8:
- the heap API, which was exit 4 in step 8 and is exported since step 13;
- a string `@[loopInvariant]` on an unreachable `cfg` block, which is now dropped (`CfgDeadInvariant`).

On a *reachable* block, such an annotation is still exit 1 (`RejectCfgStringInvariant`), and Strata rejects it as well
(`CFGLoopElimTest.lean#14`). Errors that Strata's passes report (for example `termCheck`) are exit 1, as in
`strata verify`.

### 3.3 Failures of the exporter or plugin

| Situation | Result |
|---|---|
| exit 2 or 3, missing exporter, Boogie that Ultimate cannot parse, malformed source map | `ExceptionOrErrorResult` (`StrataExporterException`) |
| timeout while the exporter runs | `TimeoutResult` |

The corpus produced 0 internal errors and 0 Boogie parse errors (eval, "Bugs and findings"). In step 14 too: on all
2631 programs that pass Strata's type check, the plugin produced no `ExceptionOrErrorResult` (`census.md`, step 14),
and in step 15 neither (`census.md`, step 15).

---

## 4. Design choices and their reasons

### 4.1 Architecture

| Choice | Reason | Evidence |
|---|---|---|
| A Lean exporter plus a thin Ultimate source plugin | The exporter parses, type-checks and runs passes with Strata's own code, so it accepts what Strata accepts. Strata's CLI refuses phase lists that keep calls and loops, so the passes are called as Lean functions, and the exporter establishes their preconditions itself, e.g. by rejecting polymorphic procedures before `monomorphizeFunctions` | `PLAN.md` "Decisions", "Risks"; `Driver.lean` `runPasses` |
| `.bpl` as the interchange format | `AutomizerBpl.xml` and every other Boogie toolchain work unchanged, with no Java translation of Strata's AST | plugin README |
| A source map (`.bpl.map.json`) | Ultimate's Boogie grammar allows no attributes on assignments, `havoc` or spec clauses. So each statement and clause is on its own line, and the map gives each line's Strata range, label, check text and generated flag, plus a table from Boogie names to Strata names | exporter README "Usage" |
| Spec clauses located by their end line | the Boogie parser starts a clause at the end of the previous symbol | `PLAN.md` step 1; `StrataLocationRelocator` |
| Pinned versions: Strata `f4cb73261`, Lean `v4.35.0` | Strata's syntax and API move fast; updating the pin is a separate step | `PLAN.md` "Risks" |

### 4.2 Translation

| Choice | Reason | Evidence |
|---|---|---|
| Names: `A-Za-z0-9_` kept, other characters become `$HH`/`$UHHHHHH`, keywords get `$k`. Generated names always contain `$` followed by a lower-case letter | the escaping is reversible and cannot clash with generated names | exporter README "Identifiers"; `Names` |
| `inout g` becomes an input `g$in` and an output `g`, with `g := g$in` first in the body; `old g` becomes `g$in`. No globals | avoids `old` on parameters (E3) and the `old(g)` bug in entry procedures (E3b) | `Params`, `s35a_old_inout` |
| `exit l` becomes `goto l$exitN`, with unique labels. Never `break` | `break` labels are ignored (E1), and repeated labels mix up control flow (E2) | `Labels`, `s01a_exit_nested`, `s32a_labels_siblings` |
| Locals are hoisted with unique names; `havoc x` stands at the declaration | an uninitialised local is fresh in every iteration (S2), and sibling blocks may reuse a name (C5) | `Locals`, `s31a`, `s36a_sibling_locals` |
| The callee's `free requires F` becomes `assume F` before each call | Strata assumes free preconditions before it checks the others; Ultimate does not (U1) | `FreeRequires`, `s34a_free_requires_order` |
| `opaque P` becomes a contract-only `P` plus `P$body` | Ultimate would enter the opaque body (S3) | `Opaque`, `s06a_opaque_callee` |
| `lemma L` becomes `procedure lemma$L` that asserts L | a lemma turned into an axiom would become an assumption (S6) | `s_lemma` |
| An axiom after a procedure or lemma with a body becomes `axiom g ==> F`, and later procedures start with `assume g` (task C) | axiom scope (S1): Strata applies it only to later declarations; an axiom after only bodyless procedures stays as it is | `AXIOM-SCOPE.md`; `s30a_axiom_first`, `late_axiom_*` |
| Strata's passes run: `eraseAscriptions`, `termCheck`, `precondElim`, `monomorphizeFunctions` | Checks without Boogie syntax would vanish (S4): `precondElim` writes the checks of safe operators and function `requires`, keeping their short-circuit guards (U3), and `termCheck` writes the termination checks. Monomorphization avoids type parameters (C1) | `Functions`, `s08g_*`, `s_inline_function`, `s07_poly_function` |
| `int.divT`/`int.modT` become `$divT`/`$modT` functions with Strata's SMT definition | `/` and `%` are Euclidean (E5) | `Arith`, `s08b_*` |
| Bit-vectors use `{:builtin}`, never `{:bvbuiltin}`; `sMod` becomes `bvsrem`; `extract` becomes `[hi+1:lo]` | Ultimate ignores `{:bvbuiltin}` (U2); Strata means `bvsrem` (E4); Boogie's upper bound is exclusive (s44) | `Bitvectors`, `s04c_*`, `s44_*` |
| A trigger group is kept only if every term applies a function without a Boogie body (or is a map select) and the group mentions the bound variable | Ultimate expands functions with bodies, which would leave invalid patterns | `Quantifiers`, `s_quantifiers` |
| A recursive Boogie function body is never emitted | Ultimate expands bodies at every use: stack overflow (C2) | exporter README "Functions" |
| `decreases` of a loop becomes `$decN := m; assert $decN >= 0` at the start of the body and `assert m < $decN` at its end | what Strata's `insertLoopInvariantAsserts` checks | `results_measure` |

### 4.3 Datatypes (step 6)

Ultimate's Boogie has no datatypes. Its `Boogie2SMT` does not declare SMT-LIB datatypes, although its SMT library
could (exporter README "Step 6").

- **Why not quantified axioms?** Axioms for constructors, testers and selectors make each constructor injective, so
  the axioms have no finite model, and z3 cannot answer satisfiable queries. Measured on small programs: timeouts,
  z3 running out of memory, or "unable to determine feasibility", after 60-300 s (`PLAN.md` step 6; exporter README
  "No quantified axioms").
- **Chosen encoding.**
  - The type is abstract. Constructors, testers, selectors, a `D$tag` function and, for recursive blocks, a `D$size`
    function are all uninterpreted.
  - For every datatype term the program mentions, the exporter assumes *ground facts*:
    - the range of the tag;
    - each tester ⇔ its tag;
    - `isC(t) ==> t == C(sel(t)…)`;
    - the selectors of constructor terms;
    - the sizes decrease, which refutes cycles;
    - enum cases, which are also applied to fields of finite types.
  - Where the facts go: before the statement, at loop heads, as `free requires F; requires F ==> P`, as guards of
    quantifier bodies, and in axioms.
  - Traces hide them (`generated: datatypeFacts`). They are written out in full, not as function bodies, because
    Ultimate expands bodies and the expanded statements would show in traces.
  - Evidence: `Datatypes`, `DatatypeFacts`; regressions `dt_*` and `strata_*`, each 2.5-8 s.
- **Fields with infinitely many values are not followed.** Following them made a record with 20 `Option` fields take
  12 s instead of 3 s (exporter README).
- **`D$size(C) >= 0`, not `== 0`, for nullary constructors.** `D$size` also stands for Strata's `adtRank`, about which
  the rank axioms say only `>= 0` (§4.5).

### 4.4 The datatype witness and polarity rule

The facts say nothing about values the program does not mention. Two cases follow from that:
- Proving `exists k :: isCons(k) && head!(k) == x` needs a witness that no fact covers. Automizer would report a false
  UNSAFE.
- An assumption `forall k :: isCons(k) ==> head!(k) != x` is refuted only by an unmentioned value. Code after it
  therefore stays reachable for Automizer, which reports a false UNSAFE there (`dt_assume_vacuous` in step 6).

The rule: a quantifier whose bound variable's type mentions a datatype is rejected
- with **existential force where the formula is proved**: `exists` in positive polarity, or `forall` in negative
  polarity (step 6);
- with **universal force where the formula is assumed**: `forall` in positive polarity, or `exists` in negative
  polarity (step 8).

How polarity is tracked:
- it flips under `!` and on the left of `==>`;
- it becomes *both* under `<==>`, `==`, an `if` condition, or a function argument;
- assigned values, call arguments, conditions, measures, constant values and function bodies count as both.

The table of proved and assumed positions is in exporter README "Quantifiers that need a witness" and in
`checkContractWitnesses` in `Export.lean`.

- **`exists` in an assumption is accepted.** Going past `assume exists k :: F(k)` is exactly the claim
  `forall k :: !F(k)`, which is accepted when asserted (`dt_quant_allowed`).
- **Non-recursive datatypes are expanded first** (`pruning.md`, part 2): `forall c : Color :: m[c] > 0` becomes a
  conjunction over the constructors, `exists p : Point :: Point..x(p) == a` becomes `exists p$x, p$y : int :: p$x ==
  a`, where no datatype term of a fresh variable is left. The rule judges the rest. A function body with such a
  quantifier is inlined first (part 3), so the rule sees where it is used, not "either polarity".
- **The rule is syntactic.** A witness that the program mentions does not help (`PluginDatatypeExistsMentioned`).
- **Cost of the step-8 half.** It loses 2 programs of the corpus (`RemoveIrrelevantDatatypes.lean#4`,
  `CounterexampleAxiomGateTest.lean#7`). Both are closed axioms. Step 8 chose this over the alternative, to accept
  closed axioms with a warning (eval, "Question 2").
- **Datatype terms of bound variables of other types** (branch `strata-datatype-terms`, `datatype-terms.md`). The
  facts of a term that mentions a bound variable guard the body whatever the variable's type, so
  `assert exists v : int :: Point..x(MkPoint(v, 0)) == a` had the same gap and gave a false UNSAFE. The plugin now
  evaluates testers, selectors, tags, size facts and equalities of constructor terms where that leaves no datatype term
  of the variables (`StrataDatatypeTerms`), and applies this rule to the quantifiers that keep one. Lambda bodies and
  results of applied function values get no facts at all; datatype terms there are rejected.

### 4.5 `rec` functions: history and the encoding chosen

| When | Encoding | Outcome | Evidence |
|---|---|---|---|
| `92ce61a1e3` (step 4) | an uninterpreted function plus a defining axiom, guarded by Strata's termination lemmas | Verdicts were correct, but z3 builds no model: the axiom for `sum` alone gives `unknown` after about 10 s. Every satisfiable query hit the 12 s solver timeout: s39c and s39d took 90-220 s, and s39d under FPandBP ran z3 out of memory. Re-measured on the corpus: of 60 exported programs, 23 were decided (22 of them without applying the function) and 37 timed out; 26 of the 27 programs that apply the function timed out | `PLAN.md` step 4; eval "Question 1"; `eval/rec_axiom.py` |
| step 4, tried | Dafny-style fuel; bounded unrolling | fuel did not help; unrolling was fast but gave a false UNSAFE for claims that need more unfoldings | `PLAN.md` step 4 |
| `b64c521521` | rejected (exit 4) | 164 programs were blocked by `rec` alone | eval "Question 1" |
| step 8 | ground evaluation, no defining axiom | of the 164 programs, 80 are exported; no timeouts (at most 16.9 s); no opposite verdicts | eval "Step 8: the recommendation, implemented"; `eval/rec_ground.csv` |

The step-8 encoding:
- The function is declared without a body and without an axiom. A body is ruled out by C2; an axiom, by the
  measurements above.
- **Ground applications.** For `f(c̄)` with closed arguments, Strata's evaluator computes `v` on the program after
  Strata's passes, and `axiom f(c̄) == v;` is written at the end of the output.
  - Budget: 1,000,000 steps and 20,000 nested calls. `fib(20)` takes 0.09 s; `fib(25)` is rejected.
  - Constants with a value count as ground. For example, `sum(c)` with `const c := 4` gives `axiom sum(c) == 10`.
    Checked by hand; there is no golden test.
- **Other applications are rejected.** This covers applications to arguments with variables: in procedures, function
  bodies, quantifiers, contracts and axioms.
  - Reason: an uninterpreted `f` proves only what holds for every function, so a SAFE would still be sound. But
    `assert sum(n) >= 0` would get a false counterexample, and `assume sum(n) == -1` would not cut the path, so a
    false UNSAFE is possible.
  - Of the 164 programs, 46 have symbolic uses. They would need induction, which neither encoding has.
- **Termination and well-formedness lemmas** become `lemma$` procedures.
  - For structural measures, `D..adtRank` is written as `D$size`, and hypotheses that quantify over rank functions
    are dropped. Kept, they would violate the witness rule (83 of the 89 witness rejections in step 7).
  - A lemma with an abstracted call as a function-typed variable (`f_fn`) is rejected (22 of the 164).
- **A trigger group that mentions a `rec` function is dropped.**
- **Evidence:** golden tests `RecNeverApplied`, `RecGround`, `RecRequires`, `RecMutual`, `RecDatatype`, `PluginRec*`.
  Regressions `s39c_rec_ground`, `s39d_rec_ground` (SAFE), `rec_ground_wrong`, `s39a_rec_nonterminating` and
  `rec_terminates_structural_wrong` (UNSAFE). Each takes 2-4 s with the default settings; rerun for this document.
- `s39e_rec_unguarded_axiom`: a user's own contradictory axiom stays as written (S5). Every procedure is then
  vacuously SAFE, as in Strata.

### 4.6 Function types and lambdas (step 15)

The plugin keeps Strata's encoding (`LAMBDAS.md`): `A -> B` is the map type `[A]B`, so total and extensional as
Strata's SMT arrays; each lambda is Strata's lifted function with its quantified definition and Strata's trigger.
`StrataLambdaEncoder` beta-reduces applications of lambda terms, after inlining functions whose signature has a
function type, and drops definitions that nothing uses. The one new rejection is a quantifier over a type that
contains a function type, since a solver's model may contain only some of the functions (Strata reports such
`sat` answers as unknown). A quantified function variable that is only applied is eliminated first, exactly
(Ackermann's reduction, `rec-function-params.md`); a `rec` function with a function-typed parameter that the
program applies stays rejected for the quantifier in its definition, which guards a gap between the exporter's and
the plugin's notion of a ground application (a lambda argument; `rec-function-params.md` §6). Not chosen: ground instances of the definitions instead of the quantified ones, which
would avoid the timeouts of §5.2 but are sound only under strong conditions (`LAMBDAS.md` §7 item 1).

### 4.7 Results, backtranslation and errors

| Choice | Reason | Evidence |
|---|---|---|
| The message names the Strata obligation (`assertion l`, `postcondition l`, `precondition l of P`, `check <label> (precondition of f: …)`) from the map's `check` text | Ultimate's default text shows Boogie attributes. Only the message changes, not the check's kind, so verdicts are unaffected | plugin README "Messages"; `results_*` |
| `StrataBacktranslator` runs first in the chain, so it is applied last. It uses Strata names (`g$in` as `old(g)`, `$dec1` as `decreases`, `x@L<line>` when two names clash) and hides generated statements | traces in Strata terms | `results_inout_trace` |
| If backtranslation fails, the Boogie trace is kept and the error is logged | a result is never lost | plugin README |
| Exporter diagnostics become `SyntaxErrorResult`, `TypeErrorResult` or `UnsupportedSyntaxResult` at the Strata range; tool failures become `ExceptionOrErrorResult` | Ultimate's verdict categories | plugin README "Errors" |
| Two core changes in Ultimate, in their own commit `adf672e593`: `MonitoredProcess` copies process output as bytes (it used to garble non-ASCII text), and `ResultSummarizer` names the error in the CLI line | non-ASCII Strata messages, and error results that can be read. The separate commit lets them be upstreamed or dropped | `results_non_ascii_*`; `PLAN.md` step 5 |

---

## 5. Known limitations of results

### 5.1 Counterexamples and messages

| Gap | Evidence |
|---|---|
| A bound variable keeps its Boogie name `x$qN` in a trace only where its Strata name would clash with another identifier of the quantifier (e.g. two nested binders named `x`); otherwise it is shown as `x`. `$exitN`, `$tN`, `$fN` are labels and do not appear in traces | `StrataBoundNames.java`; `results_bound_names*.core.st` |
| `havoc x` for a local without a value appears in traces. It stands for Strata's own declaration `var x;`, so it stays. (The `assume` of a callee's free requires before a call is now marked `generated "freeRequires"` and left out of traces) | `PLAN.md` step 5; `Export.lean` `emitCall`; `s10a_free_requires_control.core.st` |
| Statements stay in Boogie syntax, printed with Strata names (`call g := Step(g, i == 0);`) | plugin README |
| Values of datatype variables are not shown | exporter README "Completeness" |
| When Ultimate merges two checks, the custom message is lost | `PLAN.md` step 5 (not re-verified) |
| A type error's CLI line says "no result", as for Boogie type errors | plugin README "Errors" |
| With `AutomizerBpl.epf`, only the first violation is reported. `AutomizerBpl-Strata.epf` reports all of them: on the 61 UNSAFE programs, 87 counterexamples instead of 61, no check left unanalysed, no verdict lost, 14 % more run time (§2) | eval "All violations" |

### 5.2 Performance and solver

- Strata's examples need the **bundled z3 4.15.4** first on `PATH`. With z3 5.1.0, `LoopSimple` runs out of memory
  (`PLAN.md` step 2).
- **Timeouts in the default settings** (60 s) for nonlinear invariants: `Examples/TwoLoops`, `Loops.lean#2`,
  `Loops.lean#3`. All three are SAFE with `AutomizerBpl-FPandBP.epf` (eval (d); study §5.4).
- **Quantified axioms over uninterpreted functions** time out with both settings: `Examples/IrrelevantAxioms`, and
  `Axioms.lean#1`, which already times out in IcfgBuilder. This is the same model-finding problem as with the
  `rec` and datatype axioms (eval (d)).
- **Lambda definitions** (step 15) are such axioms too. Where a lambda reaches its application through a variable,
  a field or a map, its quantified definition stays, and z3 runs every satisfiable query to its 12 s timeout, in
  the ICFG builder and in the trace check, so the run times out with both settings. Applications of lambda terms
  are beta-reduced and verify quickly (`LAMBDAS.md` §6).
- **`LoopSimple`** (nonlinear invariant) times out in `StrataRegressionTestSuite` with the default settings: the
  test JVM runs with assertions (`-ea`), and with them the run needs more than 60 s; without them, 6-8 s. Measured
  in step 15 with the plugin of step 14 as well, so it is not caused by step 15.
- **Exporter time:** a median of 0.1 s per program. Under load, at most 8.6 s (eval "Method").

### 5.3 Ultimate weaknesses

- Assumptions with **alternating quantifiers** (`assume forall y :: g(y); assume exists y :: !g(y)`) throw
  `UnsupportedOperationException` in Ultimate. This affects `EqualitySimplification.lean#21` and `#29`, which give
  ERROR (eval finding 3). Fixed in Ultimate on branch `strata-solidity-crashes` (`solidity-crashes.md` §2), together
  with constant maps in axioms (§1).
- After a proof, the **Hoare annotation's simplification** can hang in z3 on a lambda definition. Ultimate kills z3,
  and the solver wrapper then fails on `pop` ("Not enough levels on assertion stack"): ERROR instead of SAFE, for 2
  programs of step 15 (`LAMBDAS.md` §8.2). Since task H (branch `strata-ultimate-bugfixes`) the wrapper counts a pop
  only once z3 confirmed it, and such a run ends as a timeout, not as ERROR.
- Ultimate's CI has no Lean. `StrataRegressionTestSuite` skips when the exporter is not on `PATH` (`PLAN.md` step 2,
  "Risks").

### 5.4 Where each tool is stronger

- **Automizer decides 16 corpus programs that Strata leaves `unknown`.**
  - 6 by design (§2).
  - 3 where z3, as Strata calls it, does not decide a quantified axiom: `Cvc5FullSaturateQuant.lean#1-#3`. Strata's
    Lean test uses cvc5 with `--full-saturate-quant`.
  - 3 counterexamples that Strata cannot confirm: `Lemmas.lean#1`, `TypeAscription.lean#8,#9`.
  - 4 termination lemmas of functions that do not terminate: `AbstractedLemmas.lean#1,#5,#6,#15`.
  - Source: eval (e), "Question 1".
- **`strata verify` fails true claims about `rec` functions** in constant values, quantifier bodies and function
  bodies. It unfolds only the ground calls in procedure statements. Golden `RecGround`: `cst`, `quant` and `body` fail
  in Strata; Automizer says SAFE.
- **Strata decides 7 corpus programs that Automizer does not:** the 5 timeouts and 2 errors above (eval (d)).

---

## 6. Coverage numbers (step 14)

The corpus is Strata `f4cb73261`: 2865 distinct Core programs. There are 410 in the full set, which went through
Automizer and `strata verify`, and 2455 in the coverage set, which went through the exporter and the plugin only
(eval).

| | Full set | Coverage set | Both |
|---|---|---|---|
| exported | 377 | 2232 | **2609** |
| accepted by the plugin: Automizer verifies them | 214 | 1449 | **1663** |
| rejected by the plugin (§3.1) | 163 | 783 | 946 |
| not standalone: Strata's own error, exit 1 | 33 | 223 | 256 |
| accepted by the plugin, out of the programs Strata accepts | | | **1663 of 2609 (64 %)**; step 8: 1660; before step 8: 61 % |

In step 8 the exporter refused 949 of these programs itself (906, and 43 for the heap API). Since step 13 it refuses
none, and the plugin rejects 946.

**Automizer against `strata verify` on the 214 programs the plugin accepts** (default settings, 60 s):

| Automizer \ Strata | all pass | some fail | unknown |
|---|---|---|---|
| SAFE | **142** | 0 | 4 |
| UNSAFE | 0 | **49** | 12 |
| TIMEOUT | 5 | 0 | 0 |
| ERROR | 1 | 1 | 0 |

The tools agree on 191 programs (89 %; step 8: 190 of 213, the new one is a top-level block without checks). The
same 23 differences as in step 8:
- 6 by design (§2);
- 7 Ultimate weaknesses (§5.2, §5.3);
- 10 Strata weaknesses (§5.4).

No difference is a bug or one of the known gaps. The tools never give opposite verdicts.

**Step 15** accepts 114 more programs (1777 of 2609, 68 %), 5 of them in the full set, and changes nothing for the
others. On the 114, Automizer agrees with `strata verify` on 66, decides 4 that Strata leaves unknown, times out
on 34 and gives no opposite verdict (`LAMBDAS.md` §8.2, `eval/lambda_eval.py`).

**To rerun**, see eval "Reproduce": `eval/run.sh <exporter> <UAutomizer-linux> <strata> <Strata> <work>`, then
`eval/rec_ground.py`, `eval/plugin_census.py` (step 14; its CSV goes into `<work>`) and
`eval/analyze.py <work> eval/results.csv`. In step 8 the run took about 15 min without `strata verify`, whose step-7
results were reused; in step 14, about as long, and the plugin census about 67 min.

---

## 7. Open questions and possible future work

Only items that the sources support. Since step 13 each of them is work in Ultimate or the plugin, not in the
exporter. Numbers are programs that use the construct, and in brackets those blocked by it alone (`census.md`,
step 15), in the census's greedy order where it applies.
1. **Lambdas held in state** (34 of the 114 programs that step 15 accepts time out). Ground instances of the lambda
   definitions would avoid the timeouts, but are sound only under strong conditions (`LAMBDAS.md` §7 item 1). Also
   quantifiers over function types (36; 18), which need a result that turns UNSAFE into unknown.
2. **Strings and regular expressions** (221 and 51; 117 and 1, and 47 need exactly both), **sequences** (133; 88) and
   **sets** (29; 24). Ultimate has no syntax for them. The exporter names Strata's operators exactly
   (`{:strata_op}`), so a plugin could map them to SMT-LIB's theories. Whether `{:builtin}` sorts work with
   interpolation and backtranslation is the study's open question 4; SMTInterpol has no string theory.
3. **`cover`** (128; 92). It needs a reachability result per `cover`, not a safety check.
4. **Polymorphism:** types and datatypes with parameters (173; 49), polymorphic procedures (71; 47), lemmas (35; 15),
   functions (37; 0), quantifiers over type variables (33; 0). Ultimate throws on type parameters (C1); the plugin
   could monomorphize, or Ultimate could support them.
5. **Symbolic `rec` applications** (88; 57; 18 more programs than in step 14, found in lambda bodies). This needs an encoding with induction that does not hit z3's
   model-finding problem. The defining axiom "should not come back" (eval, "Question 1").
6. **SMT-LIB datatypes in `Boogie2SMT`**, which its SMT library supports (exporter README). This could replace the
   ground facts and the witness rule (106; 8).
7. **Relaxing the axiom scope rule** (48; 25): done in task C by scoping the axiom (`AXIOM-SCOPE.md`); only a call
   across such an axiom is still rejected.
8. **Trace gaps** of §5.1. In particular, datatype values in counterexamples.
9. **Ultimate's alternating-quantifier exception** (eval finding 3), which belongs to Ultimate, not to the frontend.
   Fixed on branch `strata-solidity-crashes` (`solidity-crashes.md`).
10. **Accepting marked declarations that only dropped axioms use** (1 program; §3.1).
11. **Operational:**
    - A missing exporter is an `ExceptionOrErrorResult`, which Ultimate counts as "no result" (`PLAN.md` step 2).
    - The Strata tests do not run in Ultimate's CI.
    - Moving the Strata pin is a separate step.
    - Commit `92ce61a1e3`'s source map is unreadable by today's plugin (eval finding 4).

### 7.1 The same items on the CFG route

The CFG route is a second way from Strata into Ultimate. Strata-fork's `coreToCfg` writes Strata's own SMT encoding
as cfg-smt JSON, and the plugin `StrataCfgReader` reads it (branch `strata-cfg-reader`). The writer exports everything
Strata supports; the reader rejects what Ultimate does not support. It accepts **2,428 of 2,599** exported programs
(after cover support; `census.md` step 16), against 1,777 of 2,609 here. On the full-set programs that both routes
accept, no verdict is opposite.

| Item above | CFG route | Where |
|---|---|---|
| 1. Lambdas; quantifiers over function types | Lambdas as Strata lifts them. A quantifier over a function type is exported, and its obligation is marked `abstraction`, so a counterexample is unknown, as `strata verify` reports it | Strata-fork `cfg-export` `6bb8c8c8`, `3541c52d` |
| 2. Strings and regular expressions | Rejected (157 and 14 programs); broad support is planned | session `strata-strings`, branch `strata-strings` |
| 2. Sequences, sets | Accepted: Strata's encoding as a declared sort with axioms, and `(Array T Bool)` | census step 16 |
| 3. `cover` | Supported: each cover has its own result | `strata-cfg-reader` `607375da1e` |
| 4. Polymorphism | Accepted, except 2 programs with polymorphic recursion, which the writer refuses | census step 16 |
| 5. Symbolic `rec` applications | Calls on values are unfolded as Strata's evaluator does. An edge that still applies such a function is marked `abstraction`, so a counterexample is unknown | Strata-fork `cfg-export` `083a1549`, `f24a1ca6` |
| 6. Datatypes | Native SMT-LIB datatypes; no witness rule | `strata-cfg-reader` U7 |
| 7. Axiom scope | Does not arise: axioms are per graph | cfg-smt format |
| 9. Alternating quantifiers | Fixed in `TransFormulaBuilder` (U6c) | `strata-cfg-reader` |
| 11. "No result" on the CLI line | Rejections, type errors and exceptions are named | `strata-limitations` A5 |

The round that measured and closed these items is `plans/strata-limitations.md` (branch `strata-limitations`).
