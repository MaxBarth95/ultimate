# Function-typed values and lambdas: how Ultimate handles them

Status: **design, step 15** (`PLAN.md`). This document comes before the code. It says how Ultimate is to verify
Strata Core programs with function-typed values and lambdas, whether it can express everything Strata can, and
why its verdicts are sound. Claims are marked:
- **checked** where a run on this branch shows them;
- **argued** where they rest on an argument;
- **to test** where step 15 still has to show them.

The results section (§8) is filled in after the implementation.

Since step 13 the exporter writes these programs faithfully, and the plugin rejects them (`census.md`, step 14:
258 corpus programs use them, 146 are blocked by them alone). Step 15 changes only the plugin.

---

## 1. What a function type means in Strata

These are taken from Strata's definition, not from example programs (Strata `f4cb73261`).

| Aspect | Strata | Source |
|---|---|---|
| Values of `A -> B` | total functions. The SMT sort is `(Array A B)`, "total and extensional, as is an SMT array" | `SMTEncoder.lean` `lMonoTyToTermType` |
| Where `A -> B` may appear | wherever a type may appear: parameters, locals, results, `inout`, constants, function signatures, datatype fields, map keys and values, quantifier binders, arguments of other function types | Lambda dialect `LMonoTy` (`tcons "arrow"`) |
| Abstraction `fun x : T => e` | lifted to a first-order function `$__lam_N(k̄)` of its captures `k̄` (the enclosing bound variables and the free variables it reads), with one axiom `forall k̄, x :: { $__lam_N(k̄)[x] } $__lam_N(k̄)[x] == e`. Several binders are nested lambdas. The same abstraction, up to the names of its captures, lifts to the same function | `Transform/LambdaLift.lean` |
| Application `f(a)` | `select(f, a)` | `SMTEncoder.lean` |
| An operator used as a value, or applied to too few arguments | eta-expanded to a lambda first (`add(1)` becomes `fun y => add(1, y)`) | `LambdaLift.lean` `etaExpand` |
| Equality `f == g` | array equality, so extensional | (sort above) |
| A free variable of function type (parameter, `havoc`) | one constant of the array sort, so an arbitrary function | `SMTEncoder.lean` `fvarToUF` |
| Quantifier over a function type | encoded, but an obligation whose query contains one (directly, under a type constructor, through datatype fields, or through the axioms of a function it applies, lifted functions included) has its `sat` answers reported as **unknown**. A solver model may contain only some functions, so `forall g` can hold in the model and fail over all functions | `LambdaLift.lean` `markSpuriousModels`, `PipelinePhase.lean` `spuriousModelsValidation` |
| An array sort indexed by an array (a function whose argument is a function) | refused in some positions, "which cvc5 rejects" (`arrayIndexedByArrayError`). A free variable of such a type is applied as an uninterpreted function | `SMTEncoder.lean` `hasArrayIndexedByArray`, `fvarToUF` |

## 2. What the exporter writes

Since step 13 the exporter performs Strata's lambda lifting itself and marks the result (`EXCHANGE.md` §2.4). For
example, `capture.core.st`:

```
procedure P(y : int) {
  var g : int -> int := fun z : int => int.add(z, y);
  assert [a]: g(1) == int.add(1, y);
};
```

is exported as follows (**checked**):

```
type {:strata_type "arrow"} arrow $a0 $a1;
function {:strata_apply} $apply<a, b>($f: arrow a b, $x: a): b;
function {:strata_lambda} $lambda1($v0: int): arrow int int;
axiom {:strata_lambda_def "$lambda1"} (forall $v0: int, $x$z: int :: $apply($lambda1($v0), $x$z) == ($x$z + $v0));
procedure P(y: int)
{
  var g: arrow int int;
  g := $lambda1(y);
  assert {:label "a"} $apply(g, 1) == (1 + y);
}
```

- `arrow A B` is Strata's `A -> B`. `$apply` is application.
- `$lambdaK(k̄)` is a lifted lambda, and its `{:strata_lambda_def}` axiom is Strata's defining axiom without the
  trigger.
- Operators used as values arrive eta-expanded. `add(1)` becomes `$lambda1()` with the body `add(1, $x)`.
- Ultimate cannot read this as it stands. `arrow` has type parameters, and `$apply` is polymorphic, which throws in
  `TypeSortTranslator` (C1).

## 3. How Ultimate handles such a program

```
x.core.st ─► exporter ─► x.bpl ─► StrataSupportChecker ─► StrataLambdaEncoder ─► relocation ─► BoogiePreprocessor ─► Boogie2SMT ─► Automizer
                                  rejects what could       arrow → map type,                    inlines function       [A]B → SMT Array,
                                  give a wrong verdict     $apply → select,                     bodies                 axioms asserted in
                                  (§5.3)                   beta-reduction,                                             every solver,
                                                           drop unused definitions,                                    triggers → :pattern
                                                           add triggers
```

### 3.1 `StrataLambdaEncoder` (new, plugin)

A program without `arrow` is returned unchanged, as the same object. In every other program, in this order:

1. **Types.** Each `arrow A B` becomes the Boogie map type `[A]B`, recursively and in every type position. Boogie
   maps are total and extensional, and Ultimate translates them to SMT arrays (`TypeSortTranslator`), which is
   Strata's sort.
2. **Application.** Each `$apply(f, a)` becomes `f[a]`.
3. **Beta-reduction.** `$lambdaK(t̄)[a]` becomes the body with `k̄ := t̄` and `x := a`. The substitution avoids
   capture.
   - Before that, an application of a function with a body is inlined if one of its arguments contains a lambda
     term. Ultimate's `FunctionInliner` would inline it anyway; doing it here makes the lambda visible as the
     head.
   - The rewrite runs to a fixpoint, with a bound. Beyond the bound, the axioms do the same work.
4. **Unused definitions.** A `$lambdaK` that nothing refers to any more is dropped together with its axiom, up to a
   fixpoint. The declarations of `arrow` and `$apply` are dropped.
5. **Remaining definitions** get Strata's trigger:
   `forall k̄, x :: {$lambdaK(k̄)[x]} $lambdaK(k̄)[x] == e`.

The example of §2 becomes:

```
function $lambda1($v0: int): [int]int;
axiom (forall $v0: int, $x$z: int :: {$lambda1($v0)[$x$z]} $lambda1($v0)[$x$z] == ($x$z + $v0));
procedure P(y: int)
{
  var g: [int]int;
  g := $lambda1(y);
  assert {:label "a"} g[1] == (1 + y);
}
```

Here the application goes through the local `g`, so the definition stays. In `apply(fun x => x + 1, 5)` with
`function apply(f, x) { f(x) }`, inlining and beta-reduction leave `5 + 1`, with no axiom.

### 3.2 Inside Ultimate

- **`BoogiePreprocessor`** inlines every function body (`FunctionInliner`, unless `{:inline false}`).
- **`Boogie2SMT`** does the following:
  - `[A]B` becomes `(Array A B)`, also as a function's result sort;
  - `g[1]` becomes `select`;
  - each axiom is translated once and asserted into every solver (`Boogie2SMT.declareAxioms`,
    `SmtFunctionsAndAxioms`);
  - quantifier triggers become `:pattern`.

  No simplification or quantifier elimination is applied to axioms.
- **Trace checks and interpolation** run with the axioms asserted.
  - The default settings use SMTInterpol for both.
  - `AutomizerBpl-FPandBP.epf` uses z3 for trace checks.
  - In the example, the trace `g := $lambda1(y); assume !(g[1] == 1 + y)` becomes `g = lambda1(y) ∧ select(g, 1)
    ≠ 1 + y`. The trigger matches `select(lambda1(y), 1)` modulo the equality, the instance gives `select(...) =
    1 + y`, and the query is `unsat`. That makes it SAFE.

## 4. Is Ultimate as expressive as Strata?

"Strata" is `strata verify` with its default solver, **checked** on the probe programs in
[`lambda-probes/`](lambda-probes/). These become regression files in step 15. "Ultimate" is the
intended result of step 15 (**to test**).

| Construct | Strata | Ultimate (step 15) | Notes |
|---|---|---|---|
| closed lambda; lambda capturing parameters, locals or bound variables (`capture`) | supported (pass) | supported: lifted function and axiom, or beta-reduced | same encoding |
| nested or curried lambdas; a lambda under a quantifier | supported | supported | lifting is innermost first; each `$lambdaK` captures the outer binders |
| function-typed parameter, local, constant, result, `inout`, `old` (`procparam`) | supported (4 of 4 pass) | supported | map-typed variables; `inout` as for any type |
| unknown function: `havoc g`, or an input (`havocfn`) | supported; a false claim **fails** | supported; a false claim is UNSAFE | quantifier-free, so SMTInterpol finds the counterexample |
| map of functions; partial application; operator as value (`partial`) | supported (2 of 2 pass) | supported | `[int][int]int`; eta-expansion is done by the exporter |
| function-typed datatype field (`dtfield`) | supported (pass) | supported | the field's type becomes a map type; the datatype facts are unchanged |
| a function taking a function, `(int -> int) -> int` (`higher` a) | supported (pass) | supported: an array indexed by an array, which SMTInterpol and z3 accept (**to test**) | Strata refuses this sort only in some positions (`arrayIndexedByArrayError`) |
| a lambda that captures a function (`higher` b, c) | true claim passes; the false claim `c` is **unknown** | true claim SAFE; false claim UNSAFE with z3, unknown with SMTInterpol | Strata marks the query because the defining axiom quantifies over the captured function. Ultimate exempts definitions (§5.3), so it can be **stronger** here |
| extensional equality of lambdas (`ext`) | equal lambdas pass; unequal ones **unknown** | equal: SAFE (extensionality, then triggers). Unequal: a counterexample needs a model of the axioms, which z3 may find and SMTInterpol does not | same meaning; completeness differs |
| quantifier over a function type (`quantfn`: `forall g :: g(0) == g(0)` passes, `exists g :: g(0) == 5` unknown) | supported; `sat` reported as unknown | **rejected** (§5.3) | Strata gets proofs here that Ultimate does not; open question 1 (§7) |
| polymorphic function types (`arrow a b` with type variables after monomorphization) | supported | rejected (polymorphism is a separate feature, `census.md`) | unchanged by this step |
| lambda in the body of a `rec` function | supported | the `rec` rules apply (`LIMITATIONS.md` §4.5); the lambda itself is no longer a reason to reject | `e_dc85c8067c` is accepted again |

**Answer.**
- The meaning is the same: both use total, extensional functions as SMT arrays, lifted lambdas with the same
  defining axioms, and the same eta-expansion.
- Ultimate rejects one construct that Strata accepts: quantifiers over function types. On these Strata can still
  prove claims and never refutes them.
- Polymorphism stays rejected, for its own reasons.
- Ultimate may decide more than Strata in two places:
  - false claims about lambdas that capture functions, with z3, by the exemption in §5.3;
  - claims that need the execution semantics, as in the rest of the frontend (`LIMITATIONS.md` §2).
- Completeness is not equal. Ultimate's default solver gives no counterexample through an axiom whose body uses
  arithmetic (§6).

## 5. Is Ultimate sound?

Ultimate's guarantee is never a wrong verdict (`LIMITATIONS.md` §1). Each verdict is taken in turn.

### 5.1 SAFE (no reachable failing check)

**Argued.**
1. The encoding is Strata's own: maps for function types, lifted functions with their defining axioms.
2. Every execution of the Strata program is an execution of the Boogie program. A model in which every function
   type denotes all functions extends to the Boogie program by interpreting each `$lambdaK(k̄)` as the function the
   lambda denotes, which satisfies its axiom. So when a solver answers `unsat` (an infeasible trace, a valid
   interpolant), the answer holds for the Strata program.
3. The encoder's rewrites keep this:
   - Beta-reduction replaces a term by an equal one; the equality is an instance of the defining axiom.
   - Inlining a function with a body is what `FunctionInliner` does anyway.
   - Dropping a definition: a symbol introduced only by its own definition, and used nowhere else, is a
     conservative extension. Removing it changes no consequence about the remaining symbols.
   - Adding a trigger restricts which instances a solver tries, not what the axiom means.

### 5.2 UNSAFE (a counterexample)

Ultimate reports UNSAFE only for a trace whose query, together with every axiom, the solver answers `sat`.
- **SMTInterpol** (default settings) answers `sat` with quantifiers present only if
  `QuantifierTheory.checkCompleteness` reports completeness. That requires every quantified clause that is not
  already satisfied to lie in the almost-uninterpreted fragment. A body with arithmetic on the bound variable is
  outside it, so the answer is unknown, and Ultimate reports unknown, not UNSAFE. **Checked** in the code; to test
  on `capture` with a false claim.
- **z3** answers `sat` only with a model it has checked against the quantified axioms (MBQI).
- A `sat` answer is a model of the query. §5.3 says when that model is a real execution.

### 5.3 Spurious models, and the one new rejection

A solver model interprets `(Array A B)` by the arrays it needs, which may be only some of the functions from `A` to
`B`. For quantifier-free queries this does not matter: the finitely many arrays the query mentions are real
functions, and every other function can be added. It matters for a quantifier over a function type:
- `assume forall g :: P(g)` can hold over the model's arrays and fail over all functions;
- the model then shows a path that no real execution takes, which is a false UNSAFE.

Strata handles this by turning such `sat` answers into unknown. Ultimate's result types cannot do that from the
plugin, so `StrataSupportChecker` **rejects** each quantifier whose bound variable's type contains a function
type. That covers the type directly, under a type constructor or map, and through the fields of a datatype. The
check covers procedures, contracts, axioms and function bodies.

**The exemption for definitions (argued, not proved).** The axiom of `$lambdaK` quantifies over its captures, and a
capture may be a function (`higher`: `twice(f)` lifts `fun x => f(f(x))` to `$lambda1(f)`). Such an axiom does not
make a model spurious.
- **The argument.**
  - Take a model `M` of the query.
  - Extend each array sort to all functions.
  - Keep every element of `M`. Two distinct arrays of `M` differ at an index of `M`, so they stay distinct.
  - Define `$lambdaK` at each new capture tuple `k̄` as the function `x ↦ e(k̄, x)`.
  - Extend the arrays of `M` at new indices in the same way. This applies when the lambda's own argument is a
    function. Every other symbol is extended arbitrarily.
  - This is well-founded, because a lambda's body mentions only lambdas lifted before it, which are already
    defined.
  - The extended model satisfies every definition, and it agrees with `M` on every term of the quantifier-free
    part of the query. So the counterexample is real.
- **Its condition:** the body `e` has no quantifier over a function type. The checker therefore exempts only the
  bound variables of `{:strata_lambda_def}` axioms and still checks their bodies.
- **Consequence:** Ultimate may refute a false claim that Strata leaves unknown (`higher` c).

### 5.4 Semantic gaps

- **None for function types.** Both sides are total and extensional.
- The known difference for Strata's `Map` (extensional in Ultimate, but in Strata only with `--use-array-theory`,
  `LIMITATIONS.md` §2) is older and unrelated.
- Quantifiers over map types and datatypes keep their existing rules.

## 6. Completeness and performance (limits, not soundness)

- **Definitions that remain.** These are lambdas reached through a variable, a field or a map.
  - A SAFE verdict needs only trigger instances, as in §3.2.
  - A counterexample needs a model of the definitions:
    - SMTInterpol gives unknown unless the body is almost uninterpreted;
    - with `AutomizerBpl-FPandBP.epf`, z3 may find one.
  - Quantified axioms have cost Ultimate time before, on `IrrelevantAxioms` and on the `rec` and datatype axioms
    (`LIMITATIONS.md` §5.2). The difference here: these are non-recursive definitions with triggers, so z3's
    instantiation terminates on them. **To test.**
- **Beta-reduction is the general remedy.** It removes a definition wherever the function position is a lambda
  term, also after inlining. The resulting query is quantifier-free unless the program has its own quantifiers. It
  does not see through assignments: `g := fun ...; g(1)` keeps the axiom.
- **Quantifier elimination.**
  - Ultimate's `PartialQuantifierElimination` (`Library-SmtLibUtils`) eliminates quantified variables from
    formulas: DER, bounds, arrays.
  - It cannot eliminate a defining axiom. The axiom is a universal statement about uninterpreted symbols, not a
    projection, and Ultimate never applies PQE to axioms.
  - The elimination step that applies here, replacing `select($lambdaK(t̄), a)` by its value, is exactly
    beta-reduction, which the encoder performs.
  - PQE does run on transition formulas in sequential composition (large block encoding, "Simplify code blocks").
    That makes `g = lambda1(y)` disappear by DER, which leaves `select(lambda1(y), 1)` for the trigger.
  - Whether a further step is worth it, beta-reduction at the SMT level after PQE, is decided by the measurements
    in §8.

## 7. Open questions

1. **Quantifiers over function types.** Ultimate could accept them, keep SAFE, and turn UNSAFE into unknown, as
   Strata does. This needs a result transformation in Ultimate (from the plugin or a post-processing step), which
   does not exist.
2. **SMT-level beta-reduction** after Ultimate's own substitution (§6), if many programs keep definitions and need
   counterexamples under the default settings.
3. **Polymorphic function types**, together with the polymorphism feature.

## 8. Results

To be filled in after the implementation:
- the regression matrix (one file per row of §4, with Ultimate's verdict under both settings next to Strata's);
- the corpus census;
- `eval/lambda_eval.py` (agreement with `strata verify`, unknowns, timeouts);
- the full-set rerun.
