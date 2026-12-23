# Plan: `rec` functions with a function-typed parameter (task G)

Branch `strata-rec-function-params`, based on `strata-frontends-merged` (`5f634962e1`).

## Goal

All 49 Python programs that export are rejected for Strata-Python's prelude functions

```
rec function List_map (@[cases] l : ListAny, f : Any -> Any) : ListAny { ... };
rec function List_filter (@[cases] l : ListAny, f : Any -> bool) : ListAny { ... };
```

Remove that blocker without any risk of a wrong SAFE or UNSAFE, then measure the 53 Python files and find the next
blockers.

## What actually rejects them (checked, not assumed)

`combined.md` says the definitions are rejected. A debug dump of the unit after pruning (A) on `arith_safe` shows:

- `List_map`, `List_filter` and their `{:strata_rec_def}` axioms are **dropped by pruning**: nothing the program
  reaches mentions them. (The checker would drop a `rec` definition anyway: Ultimate gets the values of ground
  applications only, `StrataSupportChecker`, and B flags symbolic applications.)
- The three termination lemmas `lemma$List_map_terminates_0`, `lemma$List_filter_terminates_0/1` are **kept**: they
  are procedures with a check (roots of A). They do not mention the functions.
- Each lemma has the form `forall l : ListAny :: facts(l) ==> forall f : arrow Any X :: hyps ==> C(l)`, where
  - in `List_map`'s lemma `f` does not occur at all;
  - in `List_filter`'s lemmas `f` occurs once, as `$apply(f, ListAny..head(l))`, as a hypothesis.
- The four rejections are all about the lemmas: `forall` over `(Any -> Any)` / `(Any -> bool)` (step 15,
  `checkFunctionTypeQuantifiers`) and `function type (Any -> Any), whose result type has a datatype` (F,
  `functionTypesWithDatatypeResult`, which fires on any mention of the type, here the binder of `f`).

## Options

(a) **Over-approximate the definitions** (drop the definition axiom, flag as in B). The definitions are already
gone (pruned, and dropped by the checker in any case), so this alone removes none of the four rejections. It does
not touch the lemmas.

(b) **Treat the termination lemmas of unreached functions as not reached.** Drops checks Strata makes; would need an
explicit UNKNOWN/INFO, and helps only programs that do not use the functions. Not chosen: (c) checks them exactly.

(c) **Eliminate the function-typed variable exactly (chosen).** In Strata's semantics a function type denotes all
total functions (`LAMBDAS.md` §4: SMT arrays, total and extensional). For a quantified `f : A -> B` that occurs only
as `$apply(f, t_i)`, with arguments `t_i` that mention neither `f` nor a variable bound inside `f`'s quantifier
(Ackermann's reduction):

```
forall f :: P[f(t_1), ..., f(t_n)]  <=>  forall b_1..b_n : B :: C ==> P[b_1, ..., b_n]
exists f :: P[f(t_1), ..., f(t_n)]  <=>  exists b_1..b_n : B :: C && P[b_1, ..., b_n]
C = AND_{i<j} (t_i == t_j ==> b_i == b_j)
```

Proof of the `forall` case: (⇐) given `f`, take `b_i = f(t_i)`; `C` holds, so `P` holds. (⇒) given `b̄` with `C`,
define `f(x) = b_i` if `x == t_i` (well defined by `C`), any fixed value of `B` otherwise; then `P[f(t̄)] = P[b̄]`.
`exists` is the dual. Sibling variables of the same quantifier commute with `f`, so `t_i` may mention them. With
`n = 0` the variable is removed (types are not empty).

Restrictions so that nothing else changes meaning:
- `f`'s type is `arrow A B` itself; maps of functions and datatypes with function fields stay rejected;
- if `n >= 1`, `B` is `bool`, `int`, `real` or a bitvector: the new variables need no datatype facts (F's concern:
  the exporter writes facts only for the terms it sees); if `n >= 2`, `A` too, so that `C` compares values that need
  no facts;
- lambda definitions (read by `StrataLambdaEncoder` in their form) and `rec` definitions (dropped) are left as they
  are; so are Strata's own declarations.

After this the lemmas contain no function type: List_map's loses `f`, List_filter's get `f$q1$app : bool`. They are
checked as Strata checks them (same formula, up to the equivalence), and `dropRankHypotheses` still sees its form
(universal quantifiers and implications).

Where: a new class `StrataFunctionQuantifiers`, called in `StrataCoreSource` right after
`StrataReachability.pruneAndExpand` (one-line hook), before F's simplification and the checker.

(a') **Small hook for programs that do use such a function.** `checkFunctionTypeQuantifiers` also visits
`{:strata_rec_def}` axioms, which the checker drops right after (Ultimate never gets a `rec` definition). Skip them
there: a quantifier that Ultimate never sees cannot give a wrong verdict. F's rule still rejects a function type with
datatype result in the signature (List_map), which is right while lambda results have no facts. This is (a): the
definition is over-approximated (dropped) as for every `rec` function; symbolic applications are flagged by B.

## Termination lemmas

Kept and checked, as a normal check of the program (Strata checks them too). Nothing is dropped, nothing reported as
not checked. If Ultimate cannot prove one, the result says so like for any other assertion.

## Tests (`trunk/examples/programs/regression/strata`)

Each with a safe and a wrong twin, Strata's verdict in the header:
- `fnparam_lemma_unused[_wrong]`: a `rec` function with a function parameter that its lemma does not use (List_map).
- `fnparam_lemma_applied[_wrong]`: the parameter applied in the recursion's condition (List_filter).
- `fnparam_rec_used[_wrong]`: the function applied in the program (hook a').
- `fnquant_ackermann[_wrong]`: direct `forall`/`exists` over function types with one and two distinct arguments.
- `unsupported_lambda_quant`: its `[a]` (`forall f :: f(0) == f(0)`) is now exact; change it to a quantifier that is
  not eliminated (nested application), so that the file still tests the rejection.

Run the whole folder (182 files, `AutomizerBpl.epf`) and `loopcut/` before and after; report every difference.

## Measurement

The 53 Python Core files as written, `AutomizerBpl.epf`, 60 s, at most 2 runs at a time, every TIMEOUT/ERROR rerun
once; compare with Strata (`eval/frontends.csv`, column `strata`). Rank the next blockers by the number of programs
they stop; fix the small sound ones; report the rest. Rerun the other front ends' files (`merged/frontends.txt`) and
compare with the merged run.

## Docs

`docs/strata-frontend/rec-function-params.md` (design, soundness, measurement), a note in `LIMITATIONS.md`, a pointer
in `combined.md`'s Python section (and correct its claim that the definitions are what is rejected).

## Outcome (after implementation)

- (c) implemented as planned (`StrataFunctionQuantifiers`).
- (a') **not done**: with the hook, a program that applies such a `rec` function to a lambda got a wrong UNSAFE,
  because the exporter writes no value for that application while the plugin's `isGround` treats it as ground. The
  rejection stays; `unsupported_fnparam_rec_used` documents it (`rec-function-params.md` §6). The test
  `fnparam_rec_used[_wrong]` planned for (a') was replaced by it.
