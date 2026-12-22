# Task C: axioms after a procedure or lemma (branch `strata-late-axioms`)

Base: `188318020d` (head of `strata-lambdas`). Other sessions work in parallel on `StrataSupportChecker.java`,
`StrataCoreSource.java` and `docs/strata-frontend`; this change keeps to a new class plus small hooks.

## What triggers the rejection today

`StrataSupportChecker.checkAxiom` rejects every `{:strata_axiom}` or `{:strata_distinct}` after the first Boogie
procedure, with or without a body.

Measured on the exported Boogie of the front-end files (`strataToBoogie` of step 13 on every `.core.st` and
`.pruned.core.st`; script in the scratchpad, `late-axioms/scripts/analyze.py`):

- **Only Python has such axioms.** Laurel (18), Solidity (56) and Java (12) programs have none.
- **Python, pruned: 47 programs; unpruned: 49.** The axioms are the PySpec prelude's `invokeOn_*` axioms
  (`datetime_strptime(to_string_any(dt), "%Y-%m-%d") == dt`, `PySpecDict_modelOf_{boxed,empty,cons,insert,remove}`,
  and in the list programs also `List_*` and `DictStrAny_get*` facts): 6 to 12 per program.
- **What they follow.** Each `invokeOn_X` axiom directly follows the bodyless procedure `X` it belongs to. But the
  first procedure *with a body* comes earlier: the termination lemmas that Strata's `termCheck` generates for the
  `rec` functions `DictStrAny_insert` and `DictStrAny_remove` (`lemma$DictStrAny_insert_terminates_0`, ...), and in
  the list programs also the prelude procedures `DictStrAny_get`, `DictStrAny_get_or_none`, `List_take`,
  `List_drop`. So the cheap relaxation "accept an axiom that follows only bodyless procedures" (`PLAN.md` step 3,
  open issue) would unblock only the 2 unpruned programs whose one late axiom follows only a bodyless procedure
  (`test_exc_reject_typed_handler`, `test_method_param_reassign`), not the 47.
- **The earlier procedures share symbols with the axioms.** The termination lemmas mention the datatype functions of
  `DictStrAny` and `Any` (testers, selectors, `$tag`, `$size`), and so do the axioms. A rule "the axiom constrains
  only symbols the earlier procedures cannot observe" therefore does not apply as such. It would also need an
  argument that the late axioms cannot be inconsistent with what the earlier procedures see (an axiom equivalent to
  `false`, or one that bounds the size of a type), which no syntactic check gives: Ultimate's datatypes are
  uninterpreted sorts with facts, so a late axiom over `DictStrAny_cons` can exclude models of an earlier lemma's
  negation.
- **No forward calls across these axioms.** No procedure with a body before a late axiom calls, directly or
  transitively, a procedure with a body after it (in any of the files).
- **Corpus.** In the step-15 census, 48 of the 2609 corpus programs use the construct and 25 are blocked by it alone
  (`eval/plugin_census.csv`). Those 25 can get verdicts and are the soundness test with Strata's own verdicts.

## Strata's exact rule

`Strata/Languages/Core/ProgramEval.lean`, `eval.go` (Strata `f4cb7326`): declarations are processed in order. An
`axiom` or `distinct` is prepended to the top-level path condition. A procedure's obligations, and a lemma's, take
as assumptions the path condition at that point (`pathConditions.consume`), so exactly the axioms declared before
it. Generated lemmas (termination, well-formedness) sit where `termCheck`/`precondElim` put them, and the exporter
keeps that order (README "Strata's passes"). Bodyless procedures have no obligations. A call uses the callee's
contract in the caller's path condition, and Strata allows calls to procedures declared later (probe: `Before`
calls `After` declared after the axiom: accepted, `before_axiom` fails, `after_axiom` passes).

## Design: scope the axiom instead of rejecting it

Instead of deciding whether an axiom can matter, give it exactly Strata's scope in Boogie:

1. Every `{:strata_axiom}` / `{:strata_distinct}` axiom that follows a procedure **with a body** gets a fresh
   Boolean constant `g` (`const $axiom_scope$N: bool;`) and becomes `axiom g ==> F;`.
2. Every procedure with a body declared after it starts with `assume g1 && ... && gk;` over the guards of the
   axioms declared before it. This statement is marked as generated, so counterexamples do not show it.
3. Axioms that follow only bodyless procedures stay as they are: no obligation precedes them.
4. Rejected: a procedure with a body declared before such an axiom that calls, directly or transitively, a
   procedure with a body declared after it. Ultimate enters the callee's body (execution semantics), where the
   `assume` would bring the axiom into the caller's executions.
5. Programs without a late axiom are unchanged (same Boogie as before).

New class `StrataAxiomScope` (analysis and encoding). Hooks:
- `StrataSupportChecker.checkAxiom`: drop the rejection; `run` calls `StrataAxiomScope.rejectCallsAcross(kept, ...)`.
- `StrataCoreSource`: after `StrataLambdaEncoder.encode`, `StrataAxiomScope.encode(unit)`, and add its `assume`
  statements to the generated statements for the backtranslator.

## Why this is sound

Write `Ax<P` for the axioms before procedure `P`, `Ax` for all of them, and `G` for the guarded unit.

- **Entry at `P`.** An execution of `P` that Ultimate explores (library mode: `P` entered with its `requires`
  assumed) passes the `assume` over the guards of `Ax<P`, then `P`'s body and the bodies of procedures it calls.
  By rule 4, these callees are all declared before every guarded axiom after `P`, so their `assume`s mention only
  guards of axioms before `P`. The guards of axioms after `P` occur nowhere else than in their own axioms. So the
  models of `G`'s axioms together with the trace of `P` are exactly: a model of `Ax<P` and the trace, with the
  guards of `Ax<P` true and each later guard free. Setting each later guard to false satisfies its axiom whatever
  the axiom says, also if it is `false` or bounds a type. Hence a trace of `P` is feasible in `G` iff it is feasible
  under `Ax<P`, which is Strata's assumption set for `P`: no false SAFE (an axiom cannot make `P`'s checks hold)
  and no false UNSAFE (`P`'s traces assume all of `Ax<P`).
- **Unguarded axioms.** Axioms before the first procedure with a body, and the exporter's own axioms (constant
  values, datatype facts, `rec` values, lambda definitions), stay global as before; only the first kind changes
  position-wise, and no obligation precedes it.
- **Callee entered from a later caller.** When `L` (after axiom `A`) calls `P` (before `A`), `P`'s body runs with
  `A` assumed. Any violation found there is a violation of `P`'s checks in an execution of `P` with its `requires`
  holding (the call checks them) under more axioms, so the same trace without the `assume` is feasible from `P`'s
  own entry: nothing is reported that `P` alone would not report.
- **Lemmas** (`lemma$L`, generated termination and well-formedness lemmas) are procedures with a body, and get the
  same treatment, which is Strata's rule for lemmas.
- **Calls to bodyless procedures** use the contract in the caller's state, as in Strata; no change.

The cases named in the task are covered by the construction rather than by a syntactic check: an axiom over types
only (`forall x, y : T :: x == y`), an inconsistent axiom, and functions that call later functions (function bodies
are definitions and stay global) all only matter where the guard is assumed.

## Tests (trunk/examples/programs/regression/strata)

- `late_axiom_safe`: a late axiom used only by a later procedure, and an earlier procedure that does not need it:
  SAFE (Strata: all pass).
- `late_axiom_unsafe`: `Before` asserts what only the later axiom gives (the original study s30a): UNSAFE at
  `before_axiom` (Strata: fails there).
- `late_axiom_false_unsafe`: a late axiom `false`: the earlier procedure still fails (UNSAFE), the later holds.
- `late_axiom_type_unsafe`: a late axiom `forall x, y : T :: x == y` after a procedure that asserts `x == y`:
  UNSAFE.
- `late_distinct_*`: the same for `distinct`.
- `late_axiom_lemma_unsafe`: a lemma before the axiom.
- `unsupported_axiom_call_across`: an earlier procedure calls a later one with a body: still rejected.
- The existing `unsupported_axiom_after_{proc,lemma,check}` and `unsupported_distinct_after_proc` become
  verdict tests with Strata's verdicts.

## Measurement

Rerun only the Ultimate stage on: Python and Laurel (pruned), Solidity, Java Core files; the 48 corpus programs
that use the construct (Strata's verdicts in `eval/results.csv`, column `sv`). Compare every verdict with Strata's.
Run the regression folder before and after.
