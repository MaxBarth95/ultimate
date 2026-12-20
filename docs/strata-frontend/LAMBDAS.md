# Function-typed values and lambdas: how Ultimate handles them

Status: **implemented, step 15** (`PLAN.md`). This document says how Ultimate verifies Strata Core programs with
function-typed values and lambdas, whether it can express everything Strata can, and why its verdicts are sound.
It was written before the code; §4, §5.2, §6 and §8 now report what the runs showed. Claims are marked:
- **checked** where a run on this branch shows them;
- **argued** where they rest on an argument.

**In short.** The plugin keeps Strata's encoding: function types are SMT arrays, and every lambda has Strata's
quantified definition. Where a lambda term is applied directly, also after inlining, the plugin beta-reduces and
drops the definition; those programs verify quickly, and a false claim gets an exact counterexample. Where a
definition stays (a lambda stored in a variable, a field or a map, then applied), z3 does not finish a satisfiable
query in the presence of the definition, so Ultimate times out (§6). Its verdicts stay sound (§5).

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
   - The rewrite needs no bound. Polymorphism is rejected before, so the lambda terms are simply typed and
     strongly normalizing, and the inlined functions are not recursive (`rec` definitions are dropped before). A
     definition or a function that refers to itself would break this; the encoder throws then, since the exporter
     never writes one.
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
    1 + y`, and the query is `unsat`.
  - But Ultimate also asks satisfiable queries on the way: the ICFG builder (z3 in both settings), and the
    forward predicates of the trace check. With the definition asserted, z3 answers none of them before its
    per-query timeout of 12 s (`-t:12000`), and the run reaches the 60 s limit first. This example therefore
    times out (**checked**, §6).

## 4. Is Ultimate as expressive as Strata?

"Strata" is `strata verify` with its default solver (z3), and "Ultimate" is Automizer with this step's plugin,
under both settings of the regression folder (`AutomizerBpl.epf`, SMTInterpol for trace checks, and
`AutomizerBpl-FPandBP.epf`, z3), 60 s. Both columns are **checked** on the probe programs in
[`lambda-probes/`](lambda-probes/); both settings gave the same verdict on every probe. The probes that finish are
regression files (`trunk/examples/programs/regression/strata/lambda_*.core.st`, §8).

In the table, *the definition stays* means that a lambda reaches its application through a variable, a constant,
a field or a map, so beta-reduction does not apply.

| Construct (probe) | Strata | Ultimate | Notes |
|---|---|---|---|
| closed lambda passed to a function that applies it (`closed_apply`) | pass | SAFE | inlining, then beta-reduction: no quantifier left |
| the same with a false claim (`closed_apply_wrong`) | **unknown** | UNSAFE, exact counterexample | Ultimate is **stronger**: Strata keeps the quantified definition and marks nothing, but z3 gives up on it |
| lambda under a quantifier capturing the bound variable (`capture_bound`, `_wrong`) | pass / fail | SAFE / UNSAFE | beta-reduced |
| lambdas in `requires`, `ensures`, an invariant (`contract`) | pass | SAFE | beta-reduced |
| an operator as a value, a lambda passed twice (`lambda_eta`) | pass | SAFE | eta-expanded by the exporter, then beta-reduced |
| a constant fixed to a lambda by an axiom (`axiom_lambda`) | pass | SAFE | the definition stays, and here z3 finishes |
| lambda in the body of a `rec` function (`rec_lambda`) | pass | SAFE | the `rec` definition is dropped (`LIMITATIONS.md` §4.5), and with it the lambda |
| unknown function: `havoc g` (`havocfn`) | `a` pass, `b` **fail** | UNSAFE on `b` only | no definition, quantifier-free |
| lambda capturing a parameter, through a local (`capture`, `capture_wrong`) | pass / unknown | **timeout** | the definition stays (§6) |
| curried lambda, through locals (`curried`) | pass | **timeout** | the definition stays |
| function-typed `inout`/`out` parameters, `old` (`procparam`) | 4 of 4 pass | **timeout** | the definition stays |
| map of functions, partial application (`partial`) | 2 of 2 pass | **timeout** | the definition stays |
| function-typed datatype field (`dtfield`) | pass | **timeout** | the definition stays |
| a function taking a function, and a lambda capturing a function (`higher`) | `a`, `b` pass, `c` unknown | unknown: `c` unknown after 12 s, which stops the run before `a`, `b` | the array indexed by an array is accepted; the definitions stay |
| extensional equality of lambdas (`ext`) | `eq` pass, `ne` unknown | unknown: `ne` unknown after 12 s, which stops the run before `eq` | the definitions stay |
| quantifier over a function type, directly, in a map, or through a datatype field (`quantfn`, `unsupported_quant_*`) | pass (`exists` with a model: unknown) | **rejected** (§5.3) | Strata proves claims here that Ultimate rejects |
| polymorphic function types | supported | rejected (polymorphism is a separate feature, `census.md`) | unchanged by this step |

**Answer.**
- **Expressiveness: equal, with one exception.** The meaning is the same: total, extensional functions as SMT
  arrays, lifted lambdas with the same defining axioms, the same eta-expansion. Every construct Strata accepts is
  accepted, except quantifiers over function types (rejected, §5.3) and polymorphism (rejected for its own
  reasons). Strata proves claims under such quantifiers, and never refutes them.
- **Decided: less in practice, sometimes more.**
  - Less: where a definition stays, Ultimate times out on claims Strata proves (§6).
  - More: where beta-reduction applies, a false claim gets an exact counterexample, where Strata says unknown
    (`closed_apply_wrong`).
  - Ultimate also keeps its execution semantics, as in the rest of the frontend (`LIMITATIONS.md` §2).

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
  outside it, so the answer is unknown, and Ultimate reports unknown, not UNSAFE. **Checked** directly on the
  query of `capture` with a false claim: SMTInterpol finds a candidate model, logs "not almost uninterpreted", and
  answers `unknown`.
- **z3** answers `sat` only with a model it has checked against the quantified axioms (MBQI). **Checked:** on the
  same query it answers `unknown` at its timeout.
- So every UNSAFE verdict in the measurements comes from a quantifier-free query (§4: `closed_apply_wrong`,
  `capture_bound_wrong`, `havocfn`).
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
- **Consequence:** in principle Ultimate may refute a false claim that Strata leaves unknown (`higher` c). In the
  measurements it does not: the definitions stay there, and z3 gives up (§6).

### 5.4 Semantic gaps

- **None for function types.** Both sides are total and extensional.
- The known difference for Strata's `Map` (extensional in Ultimate, but in Strata only with `--use-array-theory`,
  `LIMITATIONS.md` §2) is older and unrelated.
- Quantifiers over map types and datatypes keep their existing rules.

## 6. Completeness and performance (limits, not soundness)

- **Definitions that remain: timeouts (checked).** These are lambdas reached through a variable, a constant, a
  field or a map.
  - A query whose answer is `unsat` is fast: the trigger instance closes it (`axiom_lambda`).
  - A query whose answer would be `sat` is not. With a quantified definition whose body uses arithmetic over an
    array sort, z3 4.15.4 (Ultimate's bundled version) runs every such query to its 12 s timeout and answers
    `unknown`, **even when the program never applies the lambda**. Checked on standalone SMT queries: one
    triggered definition `forall x :: {lam1[x]} lam1[x] == x + 1` and a satisfiable ground part; the same with
    captures; z3's own `lambda` instead of the axiom; and an uninterpreted sort with an `apply` function instead
    of arrays. All four end in `unknown`; z3 cannot conclude that MBQI's model satisfies the definition.
  - Ultimate asks such queries in every run: the ICFG builder checks its transition formulas with z3 in both
    settings, and the trace check asks for forward predicates. Each costs 12 s, so the 60 s limit is reached
    after about four. That is the timeouts of §4.
  - z3 gives up quickly with `smt.mbqi=false` (checked: `unknown` in 0.07 s, proofs by triggers unchanged). The
    plugin does not set it: it would change Ultimate's solver settings for every Strata program, and a timeout
    and a fast `unknown` give the same verdict for these programs.
  - This repeats the earlier experience with quantified axioms in Ultimate: `IrrelevantAxioms`, and the `rec` and
    datatype axioms (`LIMITATIONS.md` §5.2), which the frontend therefore replaced by ground facts. For lambdas, ground
    facts are not sound in general (§7 item 1).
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
  - It cannot help with the timeouts: they come from the definitions of lambdas held in state, which no
    elimination of quantified variables reaches. Ground facts would avoid them only under strong conditions
    (§7 item 1).

## 7. Open questions

1. **Ground instances instead of quantified definitions: not sound in the form first proposed, and not done.** The
   idea was the datatype-facts design (`LIMITATIONS.md` §4) applied to lambdas: at each application `t[a]` whose
   function position is not a lambda term, assume for each lambda `K` of the matching type the instance
   `t == $lambdaK(cK(t)) ==> t[a] == e(cK(t), a)`, where new functions `cK` recover the captures. The queries would
   be quantifier-free, so the timeouts of §6 would go. Checked on 2026-12-20, it does not work as a general remedy:
   - **A fact at the application cannot name the captures.** They are the values at the lambda's creation; `y` may
     have changed since `g := fun z => z + y`. Hence the functions `cK`, which need a fact at the creation.
   - **The fact first proposed, `cK($lambdaK(s̄)) == s̄`, is unsound.** It says that `$lambdaK` is injective in its
     captures, which is false: `fun x => y * 0` is the same function for `y = 1` and `y = 2`. With both facts,
     `f1 == f2` becomes false where Strata, which is extensional, has it true: `if (f1 == f2) { assert false; }`
     would be SAFE where a real execution fails (a false SAFE), and the negated claim a false UNSAFE.
   - **The sound choice fact, `$lambdaK(cK($lambdaK(s̄))) == $lambdaK(s̄)`, is useless.** It says only that
     `cK` picks *some* captures that give the same function, never the ones at the creation. z3 finds a model of
     `g == lam1(y)`, the choice fact and the instance in which `g[1] != 1 + y` (`y = 38`, `c(g) = -1`), so not
     even `g := fun z => z + y; assert g(1) == 1 + y` is proved
     ([`lambda-probes/ground/hilbert.smt2`](lambda-probes/ground/hilbert.smt2): `sat`).
   - **The injective fact makes that proof go through**
     ([`injective.smt2`](lambda-probes/ground/injective.smt2): `unsat`), and it is harmless where the program
     cannot tell two equal functions apart. Then a model can take lambdas with different captures as different
     arrays that agree with the real functions everywhere the program looks (argued, not proved). That needs all of
     the following, else the quantified definitions would have to stay:
     - no equality or disequality on a type that contains a function type (also datatype and map equality);
     - no map indexed by a type that contains a function type (a store observes the equality of keys);
     - no application of a function value under one of the program's quantifiers (it looks at every index);
     - an infinite argument type for each lambda (`int`, `real`, ...), so that an index exists where the arrays
       may differ unobserved;
     - instantiation that closes in finitely many steps: no lambda may be applicable to a function of its own type
       that it captures (`twice`), else the instances of instances do not end and a counterexample could rest on
       an application left without one.
   - **Decision (user, 2026-12-20):** not implemented. The definitions stay Strata's, with the timeouts of §6.
2. **Quantifiers over function types.** Ultimate could accept them, keep SAFE, and turn UNSAFE into unknown, as
   Strata does. This needs a result transformation in Ultimate (from the plugin or a post-processing step), which
   does not exist.
3. **SMT-level beta-reduction** after Ultimate's own substitution (§6): it would help only where PQE puts a lambda
   term into function position, and does not help with definitions reached through state.
4. **Polymorphic function types**, together with the polymorphism feature.

## 8. Results

Measured on 2026-12-20, with the build of this branch (`makeFresh.sh`, product jars identical to the target jars),
the bundled z3 4.15.4, 60 s per program. Another session's runs shared the machine (load average 12 to 48), which
can only turn verdicts into timeouts.

### 8.1 Regression files

One file per construct that finishes, both settings, in `trunk/examples/programs/regression/strata/`:

| File | Expected | Strata | Both settings |
|---|---|---|---|
| `lambda_closed_apply` | SAFE | pass | SAFE |
| `lambda_closed_apply_wrong` | UNSAFE | unknown | UNSAFE (`wrong`) |
| `lambda_capture_bound` | SAFE | pass | SAFE |
| `lambda_capture_bound_wrong` | UNSAFE | fail | UNSAFE (`wrong`) |
| `lambda_contract` | SAFE | pass | SAFE |
| `lambda_eta` (was `unsupported_lambda`) | SAFE | pass | SAFE |
| `lambda_axiom_const` | SAFE | pass | SAFE |
| `lambda_havoc` | UNSAFE | `b` fails | UNSAFE (`b` only) |
| `lambda_rec_body` | SAFE | pass | SAFE |
| `unsupported_lambda_quant` | rejected | pass | three rejections: direct, in a map, through a datatype field |

The probes that time out (§4) stay in [`lambda-probes/`](lambda-probes/) with their measured results; a test that
can only time out would test nothing. `StrataRegressionTestSuite`: 260 run, 1 failure, `LoopSimple` with the default
settings, which also times out with the plugin of step 14 when assertions are on, as in the test JVM
(`LIMITATIONS.md` §5.2). `unsupported_heap_api` now expects its remaining rejections instead of the lambda. Exporter
golden tests: 71 of 71 (the exporter is unchanged).

### 8.2 Corpus

**Census** (`census.md`, step 15): the plugin accepts **1777 of 2609** programs (step 14: 1663). 114 are newly
accepted, all of them blocked by lambdas alone in step 14; no other program changed. Of the 146 programs that
lambdas alone blocked, 32 stay rejected: 18 for a quantifier over a function type, 14 for a `rec` application in a
lambda's body that the plugin did not reach before.

**Automizer against `strata verify`** on the 114 (`eval/lambda_eval.py`, `eval/lambda_eval.csv`):

| Automizer \ Strata | all pass | some fail | unknown |
|---|---|---|---|
| SAFE | 59 | 0 | 1 |
| UNSAFE | 0 | 7 | 3 |
| TIMEOUT | 13 | 10 | 11 |
| UNKNOWN | 0 | 1 | 6 |
| ERROR | 2 | 1 | 0 |

- **No opposite verdicts.** Each of the 7 UNSAFE verdicts names the check that Strata fails, with its label.
- **66 agree.** Ultimate decides 4 that Strata leaves unknown, and each was read: `k(apply) == 0` with `k`
  uninterpreted (an operator as a value, of a higher-order type that Strata marks); `(fun y => p) == (fun y => q)`
  (extensionality); the termination lemma of `bad` in `e_dc85c8067c`, which calls itself on the same argument; and
  one SAFE.
- **34 time out**, 30 % of the newly accepted programs: the definitions that stay (§6). Strata decides 23 of them.
- **3 errors**, none from the encoding:
  - `e_db16a34963`: Ultimate throws on its own `forall x :: exists y` lemmas ("alternating quantifiers"), as on two
    programs of step 14.
  - `e_e6fde1c4c1`, `e_1481977309`: the program is proved SAFE, and afterwards the Hoare annotation's
    simplification asks z3 a query on which it hangs with the lambda definition. Ultimate kills z3, and the
    solver wrapper then fails on `pop` ("Not enough levels on assertion stack"). This is an error-handling bug in
    Ultimate (`SmtUtils.simplify` after a killed solver); it loses a verdict, never gives a wrong one.
  - A fourth error, `e_d4233ee1cd`, came from another session that replaced a jar of the tool during the run; alone,
    it is SAFE, which the CSV records.
- **Median 36 s** per program, max 78 s (with the timeouts).

**Full set.** Not rerun. Programs without a function type are unchanged by construction: the encoder returns the
same object for them, and the checker's new rule needs a function type; the census confirms that none of them
changed. The 5 newly accepted programs of the full set are in the table above (4 SAFE, agreeing with Strata, and
`e_db16a34963`).
