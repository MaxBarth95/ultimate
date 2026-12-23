# `rec` functions with a function-typed parameter: the last blocker of the Python programs

Status, 22 December 2026. Branch `strata-rec-function-params` (on `strata-frontends-merged`, `5f634962e1`). Plan:
`plans/strata-rec-function-params.md`.

## 1. Question and answer

After the six branches of `combined.md`, all 49 Python programs that export were still rejected, for two declarations
of Strata-Python's prelude:

```
rec function List_map (@[cases] l : ListAny, f : Any -> Any) : ListAny { ... f(ListAny..head!(l)) ... };
rec function List_filter (@[cases] l : ListAny, f : Any -> bool) : ListAny { ... };
```

Can the plugin accept them without risking a wrong verdict? **Yes, and exactly, without an over-approximation.** The
rejected quantifiers are in Strata's termination lemmas of the two functions, not in their definitions, and the
function-typed variable there can be eliminated by an equivalence. The lemmas are checked as Strata checks them.

On the 53 Python Core files as written: none is rejected any more (before: 49 rejected, 4 exporter errors). 11 are
SAFE, 14 UNKNOWN, 22 TIMEOUT, 2 ERROR (an Ultimate bug), 4 exporter errors; no verdict is opposite to Strata's, and
the three termination lemmas are proved in every SAFE program and violated in none. The next blockers are
Ultimate's run time, B's over-approximations and flags, and the front end's Core output (§8).

## 2. What rejected the Python programs

`combined.md` said the definitions were rejected. A dump of the unit after pruning (A) shows otherwise, for every
Python program (none uses `List_map` or `List_filter`):

- `List_map`, `List_filter` and their definitions (`{:strata_rec_def}`) are **dropped by pruning**: nothing the
  program reaches mentions them. (The checker drops every `rec` definition anyway: Ultimate gets the values of ground
  applications only, and B flags symbolic applications.)
- Their termination lemmas `List_map_terminates_0`, `List_filter_terminates_0`, `List_filter_terminates_1` are
  **kept**: each is a procedure with a check, a root of pruning, and Strata checks them too.
- Each lemma has the form

  ```
  forall l : ListAny :: facts(l) ==> forall f : arrow Any X :: rank-hyps ==> H ==> (!isNil(l) ==> size(tail(l)) < size(l))
  ```

  with `H` empty in `List_map`'s lemma (`f` does not occur), and `$apply(f, head(l))` or its negation in
  `List_filter`'s two lemmas (one per branch of the `if`).
- The four rejections were all about these lemmas: `forall` over `(Any -> Any)` and over `(Any -> bool)` (step 15,
  `LAMBDAS.md` §5.3), and `function type (Any -> Any), whose result type has a datatype` (F, which fires on any
  mention of such a type, here the binder of `f`).

## 3. Options

| Option | Effect | Chosen |
|---|---|---|
| (a) over-approximate the definitions (drop, flag as in B) | the definitions are already gone; removes none of the four rejections | no (nothing to do) |
| (b) treat the termination lemmas of unreached functions as unreached | drops checks Strata makes (would need an explicit UNKNOWN); helps only programs without lists | no |
| (c) eliminate the function-typed variable exactly (Ackermann's reduction) | the lemmas lose the function type and are checked as they are | **yes** |
| (a') let the checker skip the quantifier of a `rec` definition, which it drops anyway | needed only by programs that apply such a function (none of the 53); exposes a wrong UNSAFE, §6 | no |

## 4. The change: `StrataFunctionQuantifiers`

A new class, called in `StrataCoreSource` right after pruning (`StrataReachability.pruneAndExpand`), before F's
simplification and the checker (one-line hook). For each quantified variable `f : arrow A B` that occurs only as
`$apply(f, t_i)`, with arguments `t_i` that mention neither `f` nor a variable bound inside `f`'s quantifier:

```
forall f :: P[f(t_1), ..., f(t_n)]   becomes   forall b_1, ..., b_n : B :: C ==> P[b_1, ..., b_n]
exists f :: P[f(t_1), ..., f(t_n)]   becomes   exists b_1, ..., b_n : B :: C && P[b_1, ..., b_n]
C = AND over i < j of (t_i == t_j ==> b_i == b_j)
```

`t_i` are the syntactically distinct arguments. With `n = 0` the variable is removed. Other variables of the same
quantifier stay; triggers of a changed quantifier are dropped (they do not change the meaning).

Applied only where it is exact and needs no datatype facts:
- `f`'s type is `arrow A B` itself; a map of functions or a datatype with function fields stays rejected;
- if `n >= 1`, `B` is `bool`, `int`, `real` or a bitvector type: the new variables are bound variables of a type
  without datatypes, so the exporter's missing facts for them (F's concern) do not arise; if `n >= 2`, `A` too, so
  that `C` compares values that need no facts;
- not in a lambda's definition (read by `StrataLambdaEncoder` in its form) or a `rec` definition (dropped by the
  checker), nor in Strata's own declarations.

On the Python prelude: `List_map`'s lemma loses `f` (`n = 0`), `List_filter`'s lemmas get `f$q1$app : bool` in place
of `$apply(f$q1, head(l$q0))` (`n = 1`, no `C`). No quantifier over a function type is left, and no mention of
`arrow Any Any`, so neither rejection fires. The checker's `dropRankHypotheses` still finds its form (universal
quantifiers and implications).

## 5. Soundness

**The equivalence.** In Strata's semantics a function type denotes all total functions (Strata encodes it as SMT
arrays, total and extensional; `LAMBDAS.md` §4). For `forall`, with `O = forall f :: P[f(t̄)]` and
`T = forall b̄ :: C ==> P[b̄]`:
- `T` implies `O`: given any `f`, the values `b_i = f(t_i)` satisfy `C` (equal arguments, equal values), so `T`
  gives `P[b̄]`, which is `P[f(t̄)]`;
- `O` implies `T`: given `b̄` satisfying `C`, the function that maps each `t_i` to `b_i` (well defined by `C`) and
  every other argument to a fixed value of `B` (types are not empty) is an `f`, and `O` gives `P[f(t̄)] = P[b̄]`.

`exists` is the dual. The `t_i` mention only variables bound outside `f`'s quantifier or by the same quantifier, and a
variable of the same quantifier commutes with `f` (both universal, or both existential), so every `t_i` has one value
per choice of the other variables, as the argument needs. Removing an unused `f` is the case `n = 0` (types are not
empty).

**Verdicts.** The transformed formula has the same meaning as Strata's at every place, so both directions of the
plugin's argument (`LIMITATIONS.md` §1) carry over unchanged:
- SAFE: Ultimate proves the transformed formula, which is equivalent to Strata's.
- UNSAFE: a counterexample of the transformed formula is a model of the same program without a quantifier over a
  function type; the new variables have built-in types and need no datatype facts. Nothing that the step-15 rule
  guards against is left: the danger there was a model whose function domain is incomplete, and no quantifier ranges
  over a function domain any more.

**Termination lemmas.** They stay checks of the program, as in Strata: nothing is dropped or reported as not
checked. If a lemma fails (`fnparam_lemma_applied_wrong`: a recursive call on a list that need not be smaller when `f`
holds), Ultimate reports it as violated, and the counterexample is real (the constant-true `f` makes the function call
itself forever), where Strata says unknown.

## 6. Not done: programs that apply such a function (a')

A program that applies `List_filter` or another `rec` function with a function-typed parameter keeps its definition
`forall l, f :: List_filter(l, f) == ...`, where `f` is passed on to the recursive call and cannot be eliminated. The
checker rejects that quantifier, although it drops the definition right after. Skipping the quantifier of a dropped
definition looks harmless, but a probe (`unsupported_fnparam_rec_used`) shows that it is not:

```
rec function count (@[cases] l : IntList, f : int -> bool) : int { ... };
assert [two]: count(Cons(1, Cons(0, Cons(3, Nil()))), fun x : int => int.gt(x, 0)) == 2;   // Strata: pass
```

The exporter writes no value axiom for this application (it does not treat a lambda as ground: neither
`{:strata_rec_value}` nor `{:strata_rec_no_value}`), while the plugin's `isGround` (in `StrataSupportChecker` and in
B's `StrataOverapproximator`) does treat `$lambda1()` as ground, so B does not flag it either. With the rejection
lifted, Ultimate reported `[two]` as violated: a **wrong UNSAFE**. The rejection therefore stays, with the test that
documents why. Lifting it needs both copies of `isGround` to treat applications of lifted lambdas as not ground (then
B flags the application and the result is UNKNOWN), or the exporter to compute such values. None of the 53 Python programs applies
`List_map` or `List_filter`.

## 7. Regression tests

`trunk/examples/programs/regression/strata`, Strata's verdict in each header:

| File | Expected | What it shows |
|---|---|---|
| `fnparam_lemma_unused` | SAFE | a `rec` function with a function parameter its lemma does not use (as `List_map`) |
| `fnparam_lemma_unused_wrong` | UNSAFE | the lemma holds, the program's claim fails |
| `fnparam_lemma_applied` | SAFE | the parameter decides the recursion (as `List_filter`): two lemmas with `f(hd(l))` |
| `fnparam_lemma_applied_wrong` | UNSAFE | the lemma fails, with a real counterexample (Strata: unknown) |
| `fnquant_ackermann` | SAFE | `forall`/`exists` over function types with one and two arguments, and an unused one (Strata: `[witness]` unknown) |
| `fnquant_ackermann_wrong` | UNSAFE | two distinct arguments may give different values (Strata: unknown) |
| `unsupported_fnquant_not_eliminated` | rejected | an argument bound inside, `f` passed to a function, a datatype result |
| `unsupported_fnparam_rec_used` | rejected | §6 |

`unsupported_lambda_quant`: its `[a]`, `forall f : int -> int :: f(0) == f(0)`, is now eliminated and proved; it is
changed to `f(f(0)) == f(f(0))`, which is not, so that the file still tests the rejection.

**Whole folder**, before (the merged plugin) and after, `AutomizerBpl.epf`, 60 s: all 182 old files give the same
verdict and the same messages as before, and all 190 files (with the 8 new ones) give their expected result,
`//#Result` and `//#NotInResult` lines included. `loopcut/` (12 files, `AutomizerBpl-CutLoops.epf`): unchanged, all
as expected.

## 8. Measurements

22 December 2026, tool copy of the merged branch (`5f634962e1`, with D's `ModelCheckerUtils` fix and the
`FunctionInliner` fix) with this branch's plugin, `AutomizerBpl.epf`, 60 s, at most 2 runs at a time on a shared
machine (load 7-20 on 8 cores): times are not comparable. Every TIMEOUT and ERROR was run a second time; the second
run counts, and every one gave the same verdict again. No standby during the runs. Before: the merged run of
`combined.md` (`eval/frontends-combined.csv`).

### 8.1 Python, the 53 Core files as written

Results per program, with Strata's: `eval/frontends-python-recfun.csv`.

| Run | rejected | SAFE | UNSAFE | UNKNOWN | TIMEOUT | ERROR | exporter error |
|---|---|---|---|---|---|---|---|
| before (merged) | 49 | 0 | 0 | 0 | 0 | 0 | 4 |
| after | **0** | 11 | 0 | 14 | 22 | 2 | 4 |
| of these the 8 handwritten, before | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| the 8 handwritten, after | 0 | 0 | 0 | 2 | 6 | 0 | 0 |

The 8 handwritten programs (`eval/frontends/python`): `branch_safe` and `list_safe` UNKNOWN; `arith_safe`,
`arith_unsafe`, `branch_unsafe`, `loop_safe`, `loop_unsafe`, `param_safe` TIMEOUT.

**Comparison with Strata** (column `strata` of `eval/frontends.csv`; Strata fails no Python program, 38 pass, 15
are inconclusive): **no verdict is opposite to Strata's.**
- The 11 SAFE are all programs Strata verifies: `test_any_int`, `test_any_none`, `test_any_to_str`,
  `test_class_decl`, `test_empty_function`, `test_exc_reject_typed_handler`, `test_int_mul_zero`,
  `test_method_param_reassign`, `test_none_assign`, `test_none_conditional`, `test_type_optional_none`. Each has the
  three termination lemmas proved (`lemma List_map_terminates_0 always holds`, likewise `List_filter`'s two).
- No UNSAFE: every Python program carries B's program-wide flag (§8.3), so a counterexample is UNKNOWN at best.
- The termination lemmas of `List_map` and `List_filter` (the same in every program) are proved in each of the 11
  SAFE programs and violated in none; in the others Ultimate stops before them (UNKNOWN stops at the first flagged
  counterexample, TIMEOUT and ERROR cancel the analysis).

### 8.2 Other front ends: unchanged

The 89 other Core files of `combined.md` (Solidity 57, Laurel 18, Java 14), as written: the new class eliminates no
variable in any of them (no `Eliminated` line in any log; it then returns the unit unchanged, as the same object), so
the plugin gives Ultimate the same program as before. Verdicts after the second run of every TIMEOUT and ERROR,
against the merged run:

| | SAFE | UNSAFE | UNKNOWN | TIMEOUT | ERROR | rejected | syntax error |
|---|---|---|---|---|---|---|---|
| merged run (`combined.md`) | 34 | 33 | 2 | 8 | 5 | 4 | 3 |
| this branch | 34 | 32 | 2 | 12 | 2 | 4 | 3 |

The differences are all timing, under a load of 18-21 instead of 5-11:
- Solidity `type_ranges`: UNSAFE (`assert(801)`) before, TIMEOUT twice now. Run side by side with the merged plugin
  at the same time, both time out.
- Solidity `b3_token`, `b5_escrow`, `sum_token`: ERROR (`SMTLIBException: Not enough levels on assertion stack`, the
  toolchain timeout killing z3, `combined.md`) before, TIMEOUT now; `in_contract_invariant` the other way round in
  the first run, TIMEOUT in the second. `b2_counter` (z3 out of memory) and `b6_erc20` are ERROR as before.

No other verdict changed, and every message of the SAFE, UNSAFE, UNKNOWN and rejected programs is the same.

### 8.3 The next blockers, ranked

None of the 53 is rejected any more; what stops a verdict now:

| # | Blocker | Programs | Strata on them | Fixed here? |
|---|---|---|---|---|
| 1 | TIMEOUT at 60 s, twice: the trace check of short traces of `main` (3 to 16 statements) with the inlined bodies of the `Any` operators (`PAdd`, `PEq`, `Any_to_bool`, ...), whose predicates B measured at several hundred conjuncts (`OVERAPPROX.md`; `python.md`, "Why every Python value is `Any`") | 22, among them 6 of the 8 handwritten | 15 pass, 7 inconclusive | no: Ultimate's run time |
| 2 | UNKNOWN: a `rec` function applied to symbolic arguments on the trace (`List_len`, `DictStrAny_contains`, `List_contains`, `Any_sets!`), over-approximated by B | 8: `test_augadd_list`, `test_coerce_int_in_any_list`, `test_dict_add_key`, `test_dict_operations`, `test_list_assign`, `test_list_in`, `test_loops`, `test_tuple_unpack` | 7 pass (Strata unfolds the definitions), `test_loops` inconclusive | no: needs unfolding of `rec` definitions (`OVERAPPROX.md`, "Limits") |
| 3 | UNKNOWN with only program-wide reasons: B's flag for a quantifier over strings (the termination lemma of `DictStrAny_insert`, `key : string`) and for the dropped datatype axioms of the prelude (`invokeOn_datetime_tostring_cancel`, ...) | 6: `branch_safe`, `list_safe`, `test_class_inheritance_no_dispatch`, `test_class_no_init`, `test_function_def_calls`, `test_try_except_nested` | all 6 inconclusive | no: the flags are B's soundness argument |
| 4 | exporter error: the Core file applies `int_pow`, `float_pow`, `int_bxor` or `re_pattern_is_error`, which it does not declare (`strata verify --type-check` rejects these files too) | 4: `test_bitxor`, `test_int_pow`, `test_power`, `test_regex_positive` | the files as written do not type-check | no: the front end's output |
| 5 | ERROR `AssertionError: NNF required for sound overapproximation` in `QuantifierOverapproximator` (`Library-SmtLibUtils`), during the strongest postcondition of the trace check, both runs | 2: `test_bool_or`, `test_truthiness_float` | both pass | no: an Ultimate bug, known (two `@Ignore`d tests in `QuantifierEliminationRegressionTest`) |

On #3: in `branch_safe` the counterexample passes only the call `a := absval(-4)` of an `opaque` procedure, whose
contract only says that `a` is an `int`, so `assert a == 4` fails in the Core program's own (modular) semantics; this
is why Strata is inconclusive there. Without the program-wide flags Ultimate would report it, as it should for the
Core program, though the Python program is correct.

On #3, a refinement that would not help alone: a universal quantifier over strings in a proved formula (the
`DictStrAny_insert` lemma) does not need B's flag, since its negation only introduces a witness; but every Python
program also has the dropped datatype axioms, whose flag is needed, so no verdict would change.

Not comparable with `OVERAPPROX.md`'s run "axiom check off" (14 SAFE, 19 TIMEOUT): that run used the prelude pruned
by hand (`prune.py`) and a plugin without C, E and F; these are the files as the front end wrote them.
