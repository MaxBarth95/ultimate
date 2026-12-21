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

<!-- MEASUREMENTS -->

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
