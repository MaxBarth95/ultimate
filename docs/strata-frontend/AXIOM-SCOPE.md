# Axioms after a procedure or lemma

Until this change the plugin rejected every Strata `axiom` or `distinct` declared after the first procedure or lemma
(`LIMITATIONS.md` §3.1). It now gives such an axiom Strata's scope in Boogie, and rejects only a call that would cross
it. Plan and the analysis that led to it: `plans/strata-late-axioms.md`. Code: `StrataAxiomScope` in the plugin.

## Strata's rule

`ProgramEval.lean`, `eval` (Strata `f4cb7326`): declarations are processed in order. An `axiom` or `distinct` joins
the top-level path condition. Each obligation of a procedure or lemma assumes the path condition at that point, so
exactly the axioms declared **before** it. The lemmas Strata generates (termination of `rec` functions,
well-formedness of function bodies and axioms) are lemmas at the place where `termCheck` and `precondElim` put them;
the exporter keeps that order. Bodyless procedures have no obligations. A call uses the callee's contract in the
caller's path condition, also for a callee declared later, which Strata allows.

Boogie applies every axiom to the whole program. If an axiom after procedure `P` could be used for `P`, an axiom
that is false, or that bounds a type (`forall x, y : T :: x == y`), or that just states what `P` asserts, would make
`P` hold where Strata fails it.

## The encoding

For each Strata axiom (`{:strata_axiom}`, `{:strata_distinct}`) that follows a procedure **with a body** (a
procedure, a lemma, or a check that Strata generates):

```
const $axiom_scope$1: bool;
axiom $axiom_scope$1 ==> F;
```

and every procedure with a body declared after it starts with `assume $axiom_scope$1 && ...;` over the guards of
all such axioms before it. The `assume` is marked as generated, so counterexamples do not show it. An axiom that
follows only bodyless procedures is left as it is, and so are the exporter's own axioms (values of constants,
datatype facts, values of `rec` functions, definitions of lambdas), which hold in every Strata model. A program
without a late axiom gets exactly the Boogie it got before.

**Rejected:** a procedure with a body declared before such an axiom that calls, directly or through other
procedures with a body, a procedure with a body declared after it. Ultimate enters the callee's body, so the
callee's `assume` would bring the axiom into the caller's executions; Strata uses the callee's contract under the
caller's axioms. The message names both procedures and is reported at the axiom
(`unsupported_axiom_call_across`).

## Why it is sound

Let `Ax<P` be the axioms declared before procedure `P`.

- **An execution that starts in `P`** passes the `assume` over the guards of `Ax<P`, then the bodies of `P` and of
  the procedures it calls. By the rejection, all of these are declared before every guarded axiom after `P`, so no
  guard of an axiom after `P` occurs on the path. Each such guard occurs only in its own axiom, and choosing it
  false satisfies that axiom whatever it says. So a path from `P` is feasible in the guarded program if and only if
  it is feasible under `Ax<P`: Strata's assumptions for `P`. That excludes both a false SAFE (the later axiom
  cannot help `P`, also when it is inconsistent or constrains only a type) and a false UNSAFE (`P` keeps all of
  `Ax<P`).
- **An earlier callee entered from a later caller** (`L` after the axiom calls `P` before it) runs with more axioms.
  A violation found there is a feasible path of `P`'s body from a state that satisfies `P`'s `requires` (the call
  checks them), so the same path without the later axioms is feasible from `P`'s own entry: nothing is reported that
  `P` alone does not have.
- **Lemmas** and generated checks are procedures with a body in the Boogie and are treated alike, which is Strata's
  rule for lemmas.
- **Calls to bodyless procedures** use the contract in the caller's state, as in Strata.

This makes a syntactic relevance test unnecessary ("can the axiom constrain a symbol an earlier procedure can
observe?"). That test would not have been enough on its own: on the Python programs, the earlier procedures (the
termination lemmas of `DictStrAny_insert` and `DictStrAny_remove`) share the datatype functions of `DictStrAny` and
`Any` with the late axioms, and an argument that the late axioms cannot exclude a model of an earlier lemma's
negation would need their consistency over Ultimate's loose datatype encoding, which no syntactic check gives.

## Where it occurs

Measured on 21 December 2026 with Automizer (`AutomizerBpl.xml`, `AutomizerBpl.epf`, 60 s) on the step-15 tool,
with only the plugin's classes replaced, before and after the change. The machine was shared with other sessions
(load about 35 on 8 cores), so times are not compared.

**Front ends** (`python.md`, `other-languages.md`). Only Python has such axioms: the PySpec prelude's `invokeOn_*`
axioms (`datetime_strptime`, `PySpecDict_modelOf_{boxed,empty,cons,insert,remove}`, and in the list programs facts
about `List_*` and `DictStrAny_get*`), 6 to 12 per program. Each follows its own bodyless procedure, but the first
procedures with a body come earlier: the termination lemmas Strata generates for `DictStrAny_insert` and
`DictStrAny_remove`, and in the list programs the prelude procedures `DictStrAny_get`, `DictStrAny_get_or_none`,
`List_take` and `List_drop`. So accepting only axioms that follow bodyless procedures (`PLAN.md` step 3) would not
have helped. No procedure calls across one of them.

| Programs | Late axioms | Before | After |
|---|---|---|---|
| Python, pruned (53 files, 49 reach the plugin) | 47 | 49 rejected; 47 of them also for the axiom scope | 49 rejected, none for the axiom scope; still for strings (49), datatype quantifiers in axioms (49), `rec` applications (47) |
| Python, unpruned | 49 (2 of them after bodyless procedures only, which now need no guard) | not rerun | |
| Laurel (18), Solidity (56), Java (12) | 0 | | unchanged: the plugin returns the same Boogie |

The 4 Python files that do not reach the plugin are Strata's own errors (exit 1), before and after.

**Corpus.** The 48 corpus programs of the step-15 census that use the construct (`eval/axiom_scope.csv`, with
`strata verify`'s verdicts; `--heap-api on` for the 7 `CounterFixtures`):

| Before | After | Programs |
|---|---|---|
| rejected | UNSAFE | 20 |
| rejected | SAFE | 4 |
| rejected | ERROR | 1 |
| rejected | rejected, for other constructs (`cover`, sequences, datatype quantifiers, quantifiers over function types, heap datatypes) | 23 |

Strata's verdicts:
- **All 20 UNSAFE** report a check that `strata verify` fails.
- **SAFE:** `e_df4b6babb1` (Strata: all pass), `e_f0b13364c1` (2 pass, 1 unknown), and two opposite verdicts that are
  Strata's incompleteness, not Ultimate's error: `e_ccc8cc3c4c` (`recFn`) and `e_6f75168fc9` (`recAxiomLemma`), both
  from `CounterexampleAxiomGateTest.lean`. In `recFn`, `axiom forall a : T :: sumTo(3) == 6 ==> a == k` makes `T`
  a singleton, since `sumTo(3)` is 6; in `recAxiomLemma`, `axiom sumTo(3) == 7` contradicts the definition of
  `sumTo`. Strata's query encodes `sumTo` without its definition, so the CLI reports `same` and `lc` as fail;
  the test file itself documents that `same` holds and that `lc` passes under `--cel-mode gating` (its comments and
  `#guard_msgs`). Ultimate has the value `sumTo(3) == 6` (`{:strata_rec_value}`), so it proves both. This is the
  case `LIMITATIONS.md` §2 names: claims that hold in every execution which Strata fails without `--cel-mode gating`.
  In both programs the axiom follows only Strata's termination lemmas of `sumTo`, which pass.
- **ERROR:** `e_28325e08cc` (`EqualitySimplification.lean#47`): Ultimate's `UnsupportedOperationException` for
  alternating quantifiers (`LIMITATIONS.md` §6, item 9), now reached because the axiom is no longer rejected.

No program got the new rejection (a call across a late axiom).

## Tests

`trunk/examples/programs/regression/strata`:

| File | Verdict | What it shows |
|---|---|---|
| `late_axiom_safe` | SAFE | the earlier procedure needs only the earlier axiom; the later one both |
| `late_axiom_unsafe` | UNSAFE | study s30a: the earlier procedure does not get the later axiom (was `unsupported_axiom_after_proc`) |
| `late_axiom_false_unsafe` | UNSAFE | an inconsistent later axiom does not make the earlier procedure hold |
| `late_axiom_type_unsafe` | UNSAFE | a later axiom over a type only (`T` a singleton) |
| `late_axiom_lemma_unsafe` | UNSAFE | a lemma before the axiom (was `unsupported_axiom_after_lemma`) |
| `late_axiom_after_check_safe`, `late_axiom_after_check_unsafe` | SAFE, UNSAFE | a well-formedness check that Strata generates (was `unsupported_axiom_after_check`) |
| `late_distinct_safe`, `late_distinct_unsafe` | SAFE, UNSAFE | `distinct` (was `unsupported_distinct_after_proc`) |
| `late_axiom_called_safe` | SAFE | a later procedure calls an earlier one |
| `unsupported_axiom_call_across` | rejected | an earlier procedure calls a later one with a body |

The whole regression folder, before (131 files) and after (138): every file that exists in both runs has the same
verdict. The four old `unsupported_axiom_after_*`/`unsupported_distinct_after_proc` files became the `late_*` verdict
tests above, and the new files give their expected verdicts.

**Rerun.** `eval/axiom_scope_analyze.py <exported .bpl files>` lists the late axioms and calls across them. The
corpus rows of `eval/axiom_scope.csv` come from running Automizer as above on the 48 programs, and `strata verify`
(with `--heap-api on` for the `CounterFixtures`) on the same files.
