# Plan: reject only what the program reaches; expand quantifiers over simple datatypes

Branch `strata-prune-quantifiers`, based on `188318020d` (head of `strata-lambdas`, step 15). Task A of five parallel
sessions (B: over-approximation flag, C: axioms after procedures, D: two Ultimate crashes, E: loop invariants).

Motivation: `docs/strata-frontend/other-languages.md` and `python.md`. The plugin rejects every Solidity, Laurel and
Python program for declarations of the front ends' preludes that the program never uses; with the prelude pruned by
hand (`eval/frontends.py`, `prune_core`), Laurel went from 0 to 11 of 18 programs reaching Ultimate and Solidity from
0 to 22 of 57. 34 of the pruned Solidity programs are then rejected only for the frame condition
`forall o : Composite :: forall f : Field :: ...` in a function body.

Both changes run in the plugin, on the Boogie the exporter writes, before `StrataSupportChecker`:

```
parse Boogie -> StrataReachability.prune -> StrataDatatypeQuantifiers.expand -> StrataSupportChecker.check
             -> StrataLambdaEncoder.encode -> relocate
```

Each is a new class; `StrataCoreSource` gets a hook of a few lines. `StrataSupportChecker` is not changed.

## 1. `StrataReachability`: drop the declarations the program does not reach

### Roots

Ultimate checks every procedure with a body (library mode). Dropping one that has a check would make a SAFE claim less
than Strata checks. A procedure with a body but **no check** is a different matter: Ultimate verifies nothing in it, and
Strata has no obligation in it, so dropping it changes no verdict. The roots are therefore:

- every procedure with a body that has a check: an `assert` (also the exporter's generated ones: preconditions of
  safe operators and functions, measures, lemmas), a non-free `ensures` of the procedure, a non-free loop invariant, a
  call of a procedure with a non-free `requires` (checked at the call), or a `cover` (a marked `assume`, which the
  checker then rejects as before). The exporter writes every Strata obligation as one of these (exporter README,
  "Usage", the `check` table), so "no check in the Boogie" means "no obligation in Strata";
- every axiom that mentions no declared name (it constrains only built-in types; `axiom false` stays).

Nothing with a check is dropped, so nothing needs to be reported for the procedures. A procedure without a check is
kept when a kept procedure calls it (Ultimate enters its body).

The front ends' preludes have procedures with bodies: Solidity 128 (`$bitAndU8$pre1`, ...), Laurel and Python ~30
(`$bitAndU8`, the polymorphic `$nullableRefValue<T>`, ...). Measured below whether they have checks; if some have and
block programs, that is reported, not hidden: keeping them is the price of not claiming less than Strata.

### Edges

A kept declaration reaches every declaration it mentions:
- function applications, identifiers (constants, global variables), named types (also inside map types, type
  arguments, signatures, local variables and bound variables), called procedures; for a procedure its whole
  declaration: signature, contract and body;
- a type synonym its definition;
- a datatype is one unit: reaching the type, a constructor, tester, selector, `D$tag` or `D$size` reaches all of them
  (the exporter's facts and the quantifier expansion of part 2 need all constructors);
- **axioms**: an axiom that mentions anything reached (a function, constant or type) is kept, and then everything it
  mentions is reached; iterated to a fixpoint. An axiom can constrain a reached function through an unreached one
  (`axiom forall x :: f(x) == g(x)` with `f` reached), and through a reached type (`axiom forall x, y : T :: x == y`), so
  types count as mentions.
- definitional axioms are keyed to the name they define instead: the definition of a lifted lambda
  (`{:strata_lambda_def}`, kept iff the lambda is reached, as `StrataLambdaEncoder` requires both or neither), and a
  `rec` function's definition, ground values and uncomputed values (`{:strata_rec_def}`, `{:strata_rec_value}`,
  `{:strata_rec_no_value}`, kept iff the function is reached; the checker needs the definition of a reached `rec`
  function). A definition `f(c̄) == v` or `forall x̄ :: lambda(k̄)[x] == e` with `f`/`lambda` unreached constrains
  nothing else: any model of the rest extends by choosing `f`/`lambda` as defined.

### Why dropping an unreached declaration cannot change a verdict

Let `K` be the kept declarations and `D` the dropped ones. By the closure, the axioms in `D` mention no symbol of `K`:
no function, constant or type of `K` (otherwise they would be kept); they share with `K` only Boogie's built-in types
(`int`, `bool`, `real`, bit-vectors, maps over these), which every model interprets the same way. Functions and
constants of `D` occur in no kept declaration. Then:

- **SAFE**: dropping axioms only adds models, and dropped functions, constants and check-free procedures do not occur
  in the kept code. Every execution of the full program is an execution of the pruned one, with the same checks.
- **UNSAFE**: a model of `K` extends to a model of `K ∪ D` by interpreting the symbols of `D` as in any model of `D`
  alone, because the two share only the built-in types. So every counterexample of the pruned program is one of the
  full program, **provided the dropped axioms have a model at all**. If they are contradictory, Strata's verdicts hold
  vacuously, and Ultimate could report UNSAFE where Strata reports pass. This is the one assumption, the same that
  Strata makes when it prunes (its `--remove-irrelevant-axioms` reports `sat` as unknown for this reason, and its
  default is `off`). The plugin states it: when it drops an axiom, it reports an info result that names the number of
  dropped axioms and the assumption.
- **Shared types**: an axiom about unreached functions over a reached type can constrain that type (its cardinality,
  `forall x, y : T :: inj(x) == inj(y) ==> x == y` with `inj : T -> bool` forces at most two values). Counting types as
  mentions keeps such axioms.
- The axiom scope rule (axiom after the first procedure) is checked on the pruned program. That is sound: the rule
  exists because a Strata axiom does not apply to the procedures before it, and a dropped procedure has no checks.

Strata's relevance rule (`Strata/Transform/IrrelevantAxioms.lean`) works per goal over the function call graph
(`Precise`: functions of both sides of an implication; `Directed`: through constants), keeps axioms without constants,
and treats the result as possibly incomplete. Ours is per program and closed under types, so it keeps more, and it
needs no re-check because only axioms disjoint from the kept part are dropped.

## 2. `StrataDatatypeQuantifiers`: expand quantifiers over simple datatypes

A datatype `D` is *expandable* if it has no type parameters, no `D$size` (the exporter writes it only for recursive
blocks), no function type in its fields, and every field type is a built-in primitive type (`int`, `bool`, `real`,
bit-vectors), a map over such types, an uninterpreted type without parameters, or an expandable datatype. So it is not
recursive, and the expansion ends with no bound variable of a datatype type. (Fields of a recursive datatype would
leave a bound variable without the exporter's facts about it; such quantifiers keep the current rule.)

For `Q x : D, rest :: B` (`Q` forall or exists) with constructors `C_0 ... C_k` of `D`:

```
forall x : D, rest :: B   ==>   AND_i  forall rest, y_i1 .. y_in :: G_i ==> B[x := C_i(y_i)]
exists x : D, rest :: B   ==>   OR_i   exists rest, y_i1 .. y_in :: G_i && B[x := C_i(y_i)]
```

with fresh `y`, one per field, and no quantifier if nothing is left to bind. This holds in Strata's semantics because
every value of `D` is built by exactly one constructor (term algebra). It is repeated until no quantifier over an
expandable datatype is left (field types are smaller, so it ends).

`G_i` gives the new term `C_i(y_i)` the facts the exporter writes for a constructor application (README "Step 6"):
`D$tag(C_i(y)) == i` (if `D$tag` exists), `isC_i(C_i(y))`, `!isC_j(C_i(y))` for `j != i`, and `sel_ij(C_i(y)) == y_ij`.
A nullary constructor is a constant whose facts are global axioms, so it gets no guard. The guard is where the
exporter puts the facts of a term that mentions a bound variable (`forall x :: F ==> B`, `exists x :: F && B`). So the
result is what the exporter writes for the Strata formula with the quantifier expanded by hand, `forall r : int ::
... MkComposite(r, T) ...`, which the plugin accepts today: the existing guarantee (LIMITATIONS.md §4.3, §4.4) covers
it, and the witness rule has nothing to say about quantifiers over `int`.

Simplifications, each valid in every model of the guard and the exporter's global axioms:
- `sel_ij(C_i(y))` to `y_ij`, `isC_j(C_i(y))` to true/false, `D$tag(C_i(y))` to `i`, for the new terms (the guard
  states exactly these), and for nullary constructors (their axioms);
- `e == e` to `true`; two different nullary constructors of one datatype, or two new terms of different constructors,
  `==` to `false`; two new terms of the same constructor to the equalities of their fields;
- literal `true`/`false` in `&&`, `||`, `==>`, `!`, `if`.

Triggers of an expanded quantifier are dropped (they mention `x`; dropping a trigger keeps the meaning). The
definition of a lifted lambda keeps its own quantifier (the form `StrataLambdaEncoder` reads); its body is expanded.

The bound variable's uses after substitution: the exporter's guard on `x` (`isMkComposite(x) && x == MkComposite(
Composite..ref(x), ...) && Composite..typeTag(x) == T`) becomes `true && C(r, t) == C(r, t) && t == T`, then `t == T`,
then (after expanding `t`) `true`. Testers and selectors in the body are simplified the same way.

Cost: the body is copied once per constructor, per expanded variable: `|Field| * |TypeTag|` copies for the Solidity
frame. Measured on the programs below.

## Revision after the first experiments (2026-12-21)

**The guard is not exact.** The first implementation put the facts of `C_i(y)` as a guard, as the exporter does for
terms that mention a bound variable. `dt_expand_record` (`assert exists p : Point :: Point..x(p) == a && ...`) then
gave UNSAFE where Strata passes: Ultimate cannot prove the guard for any witness, since testers and selectors are
uninterpreted and the guard is not an assumption. The same holds in the other direction: in an assumption
`forall y :: G ==> B`, a model makes `G` false and the assumption is vacuous.

**This gap exists without this branch.** The step-15 plugin gives a wrong UNSAFE on three three-line programs that
Strata passes, because the exporter's facts for a term that mentions a bound variable of a quantifier over `int` are
only a guard, and the witness rule looks only at quantifiers over datatypes:
- `assert exists v : int :: Point..x(MkPoint(v, 0)) == a` (existential force where proved);
- `assume forall v : int :: !(Point..x(MkPoint(v, 0)) == a); assert false` (universal force where assumed);
- `assume forall v : int, w : int :: MkPoint(v, w) == p; assert false`.
Reported, not fixed here (it changes what the checker accepts on the whole corpus); see the report.

**Revised part 2: expand only where it is exact without a guard.** A bound variable `x` of a simple datatype is
expanded only if
- (before) the body mentions no datatype term that depends on `x` or on a bound variable of a type without datatypes,
  other than `x` itself and selector and constructor terms built from `x` (these simplify away). The exporter writes
  facts for each datatype term, so such a term shows as a tester, selector, tag or constructor applied to it, or as
  its equality with a nullary constructor; and
- (after) no tester, selector, tag or constructor is applied to a term with a fresh variable.
Then the result has no datatype term that depends on its bound variables, and needs no facts: its meaning in
Ultimate is its meaning in Strata. Otherwise the quantifier stays as it is, and the checker's witness rule judges it
as before. `C(y) == t` becomes `isC(t) && sel_1(t) == y_1 && ...` when the fields have no datatype types other than
enums (the exporter writes the facts of `sel_j(t)` for finite fields of a mentioned `t`).

**Part 3: inline functions whose body quantifies over a datatype.** The Solidity frame condition does not pass the
check above: it mentions `readField($heap, o, f)`, a `$Box` that depends on `o` and `f`, and uses `MkComposite(r, T)`
as a map index; only facts for all values would make its expansion exact (the exporter's "no quantified axioms").
But it is only ever *asserted* (`assert f$post2$asFunction(...)`), a position where the witness rule accepts a
`forall` over a datatype. The checker rejects it because it judges a function body in both polarities, since Ultimate
expands the body at each application. `StrataFunctionInliner` does that expansion first, for the functions whose body
(after part 2) still has a quantifier over a datatype: each application becomes the body with the arguments
substituted (simultaneously, without capture), the function is dropped, and the checker judges each quantifier where
it is used, with the existing rule. Ultimate would expand the body at the same places; the exporter already writes
the facts of an inlined body at each call. Trigger groups that are no longer valid patterns are dropped.

Pipeline: `prune -> expand -> inline -> check`.

## Tests (trunk/examples/programs/regression/strata)

Each with a safe and an unsafe case:
- pruning: an unused function with a string / an unused polymorphic datatype / an unused axiom about it, with a
  reached procedure (Safe and Unsafe); a check-free procedure with an unsupported construct that nothing calls; a
  reached unsupported declaration is still rejected (Unsupported).
- expansion: `forall` over an enum in a function body (Safe, Unsafe), `exists` over a single-constructor record
  in an assertion and an assumption (Safe, Unsafe), the Solidity frame condition in miniature (Safe, Unsafe), a
  recursive datatype still rejected (existing `unsupported_datatype_*`).
- Existing tests that use a non-recursive datatype to test the witness rule (`Option` in
  `unsupported_datatype_exists_ensures`, `_exists_invariant`) are switched to `List`, so they keep testing the rule.

The whole folder before and after, on a copy of UAutomizer with this plugin.

## Measurement

The Ultimate stage on all Solidity, Laurel, Python and Java Core files as written (not pruned), before (step-15
plugin) and after: rejected / SAFE / UNSAFE / UNKNOWN / TIMEOUT / ERROR, compared with the pruned measurement in
`other-languages.md` and `python.md`, and every verdict with Strata's. Results go to a new doc
`docs/strata-frontend/pruning.md` and a short note in `LIMITATIONS.md`.

## Outcome (2026-12-21)

Implemented as revised: `prune -> expand (exact only) -> inline -> check`. Measured in
`docs/strata-frontend/pruning.md`: Solidity 0 -> 53 of 57 past the plugin (35 then stop at Ultimate's `$mapConst`
error), Laurel 0 -> 13 of 18, Python 0 -> 0, Java unchanged; no verdict opposite to Strata's. Part 2 expands no
quantifier of the corpus (the Solidity frame needs part 3). The gap with datatype terms of non-datatype bound
variables is reported there, not fixed.
