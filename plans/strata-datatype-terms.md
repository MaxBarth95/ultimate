# Plan: no wrong UNSAFE from datatype terms of bound variables, lambdas and function values

Branch `strata-datatype-terms`, based on `188318020d` (head of `strata-lambdas`, step 15). Task F of the parallel
Strata sessions. The gap was found by session A (`strata-prune-quantifiers`, `docs/strata-frontend/pruning.md`,
"A gap found on the way, not fixed").

## 1. The bug

### 1.1 Datatype terms of a bound variable (the gap session A found)

While it prints a quantifier `Q x :: B`, the exporter collects the datatype facts (`DtInfo.wf`, `DtInfo.con`, the
facts of called function bodies) of every term that mentions `x` and puts them in front of the body as a guard
(`Export.lean`, `printExpr`, case `.quant`):

```
forall x :: F(x) ==> B(x)        exists x :: F(x) && B(x)
```

In Strata's semantics `F(x)` is true for every `x`, so the guard changes nothing. In Ultimate the datatype functions
are uninterpreted and `F(x)` is only a guard: a model may make it false for some or all `x`. So, exactly as for
quantifiers *over* datatypes (LIMITATIONS.md §4.4), whatever the type of `x`:

- **existential force where the formula is proved** (`exists` positive, `forall` negative, in an `assert`, an
  invariant, an `ensures` the body proves, a `requires` the calls prove; and both polarities in values, conditions
  and function bodies): Ultimate has to prove `F(w)` for the witness `w`, which the facts do not give. It reports a
  counterexample: **wrong UNSAFE**.
- **universal force where the formula is assumed** (`forall` positive, `exists` negative, in an `assume`, `axiom`,
  `free requires`, the `requires` a body assumes, an `ensures` callers assume; both polarities in values and function
  bodies): a model can make `F` false everywhere, so the assumption constrains nothing and the code after it stays
  reachable: **wrong UNSAFE**.
- The two other combinations are the ones §4.4 already accepts (a `forall` that is proved, an `exists` that is
  assumed, by duality).

The witness rule of `StrataSupportChecker` only looks at quantifiers whose bound variable has a datatype type, so all
of these are accepted today. Reproduced with the step-15 plugin (60 s, AutomizerBpl.epf); every one is verified by
`strata verify`:

| Program (body) | Position | Ultimate |
|---|---|---|
| `assert exists v : int :: Point..x(MkPoint(v, 0)) == a` (P) | proved, exists | UNSAFE |
| `assume forall v : int :: !(Point..x(MkPoint(v, 0)) == a); assert false` (Q) | assumed, forall | UNSAFE |
| `assume forall v, w : int :: MkPoint(v, w) == p; assert false` (R) | assumed, forall | UNSAFE |
| tester: `exists v :: Point..isMkPoint(MkPoint(v, 0)) && v == a` | proved | UNSAFE |
| nested: `exists v :: List..head(List..tail(Cons(0, Cons(v, Nil())))) == a` | proved | UNSAFE |
| `if` on a tester inside `exists` | proved | UNSAFE |
| `!(forall v :: !(...))` in an `assert` | proved, negative forall | UNSAFE |
| `exists` in an `ensures` | proved | UNSAFE |
| `forall` in a `requires` of a procedure with a body | assumed | UNSAFE |
| `assume forall v :: !(Point..x(MkPoint(v, 0)) == v)` | assumed | UNSAFE |
| uninterpreted function of a constructor term: `forall v :: g(MkPoint(v,0)) != g(MkPoint(x(MkPoint(v,0)),0))` | assumed | UNSAFE |
| map index: `assume forall i :: List..isNil(m[i]) && List..isCons(m[i])` | assumed | UNSAFE (Strata: unknown) |
| uninterpreted result: same with `h(v) : List` | assumed | UNSAFE (Strata: unknown) |
| `axiom forall v : int :: f(v) == MkPoint(v, v)`, `assert Point..x(f(3)) == 3` | axiom | UNSAFE |
| function body `k(v) := Point..x(MkPoint(v, 0))`, `assert exists v :: k(v) == a` | proved | UNSAFE |
| function body returning `MkPoint(v, 0)`, `exists v :: Point..x(k2(v)) == a` | proved | UNSAFE |
| function body that is an `exists`, applied in an `assert` | function body | UNSAFE |
| `assume exists v :: !(Point..x(MkPoint(v,0)) == v)`; `assert forall v :: MkPoint(v,0) == p ==> x(p) == v` | accepted positions | SAFE (right) |

### 1.2 Two more gaps of the same kind: terms without facts

- **Lambda bodies.** `printLambda` prints the body inside `withFacts` and drops the facts. `StrataLambdaEncoder`
  beta-reduces applications of lambda terms, and the solver instantiates the remaining definitions; either way the
  instance's datatype terms have no facts at all. Wrong UNSAFE for `(fun z => Point..x(MkPoint(z, 0)))(3) == 3`,
  `Point..x((fun z => MkPoint(z, 0))(3)) == 3`, a lambda passed to a function, a lambda stored in a variable
  (`f := fun z => MkPoint(z, a); assert Point..y(f(7)) == a`), a lambda that reads a datatype variable
  (`fun z => Point..isMkPoint(p)`), and one with enum terms (`fun z => !(col(z) == Red()) && !(col(z) == Green())`).
- **Applications of function values.** `$apply(f, a)` is printed without `noteTerm`, so a result of a datatype type
  gets no facts: `procedure AR(f : int -> Point) { assert Point..isMkPoint(f(3)); }` is UNSAFE.

No gap gives a wrong SAFE: every fact is true in Strata's semantics and is only assumed or used as a guard, so
Ultimate's models include Strata's; missing or guarded facts only add models, and so only false counterexamples.

## 2. Options

(a) **Extend the witness rule** to every quantifier whose body has a datatype term that depends on its bound
    variables, rejecting the same polarities as for a datatype bound variable. Sound by the same argument as §4.4.
    Cheap, but it rejects P, Q, R and the other programs above, which Strata verifies.

(b) **Make the formulas exact.** Simplify the datatype operations on constructor terms, so that the terms that need
    facts disappear, and with them the guard; reject what remains as in (a).

Where: the guard is written by the exporter, so (b) in the exporter (simplify Strata's expression before printing, so
no facts are generated for the terms that vanish) would be the cleanest. But it needs a Lean rebuild under load,
changes many golden files, and the plugin has to judge what remains anyway. Session A's
`StrataDatatypeQuantifiers` already simplifies on the Boogie in the plugin, for its expansion. So: **(b) in the plugin,
plus (a) for the rest**, plus rejections for 1.2.

### Why simplification cannot be applied everywhere, or partly

The facts of a constructor term `C(a)` say what its selectors give. Rewriting `sel(C(a))` to `a` inside these facts
turns them into `a == a`. That is harmless only where `C(a)` itself is gone afterwards:
`p := MkPoint(1, 2); assume <facts>; assert Point..x(p) == 1` needs the fact `Point..x(MkPoint(1, 2)) == 1`, and
`assert forall v :: Cons(v, l) == p ==> List..head(p) == v` needs `List..head(Cons(v, l)) == v` from its guard (the
equality cannot be split, because `tail` is a recursive field). So the rewriting is done per quantifier, only on the
terms that mention its variables (which exist nowhere else), and **all or nothing**: the result is used only if no
datatype term that depends on the bound variables is left; otherwise the quantifier stays as the exporter wrote it.

## 3. The change

New class `StrataDatatypeTerms` in the plugin, with three hooks:

1. `StrataCoreSource`: `unit = StrataDatatypeTerms.simplify(unit, map)` after parsing, before
   `StrataSupportChecker.check` (logs the number of quantifiers made exact).
2. `StrataSupportChecker.checkWitnesses`: a quantifier whose variables have no datatype type is judged by the existing
   polarity rule if `StrataDatatypeTerms.dependentTerm` finds a datatype term of its variables; new message.
3. `StrataSupportChecker.run`: lambda definitions whose body still has a datatype term, and function types whose
   result type has a datatype, are rejected.

### 3.1 Simplification (all rewrites hold in Strata's semantics)

On terms whose constructor application mentions a variable of the set `V`:
- `sel_j(C(a))` → `a_j` if `sel_j` is a selector of `C` (a selector of another constructor stays: its value is
  arbitrary in SMT-LIB);
- `isC(C(a))` → `true`, `isC'(C(a))` → `false`, `D$tag(C_i(a))` → `i` (also for nullary constructors);
- the exporter's size facts of constructor terms: `D$size(C(a)) >= 0`, `D$size(C(a)) >= 1` (if `C` has a field of the
  block) and `D$size(C(a)) > E$size(a_j)` (for a field `j` of the block) → `true` (the exporter assumes exactly these
  for every constructor term; `D$size` is the height);
- `C(a) == C(b)` → `a_1 == b_1 && ...`, `C(a) == C'(b)` → `false`, `!=` likewise;
- `C(a) == t` with `t` not a constructor term → `isC(t) && sel_1(t) == a_1 && ...`, only if no field of `C` has a
  datatype type other than an enum (the facts of `t` cover enum fields, not others);
- syntactically equal sides → `true`; comparisons of integer literals; literal truth values propagated through `!`,
  `&&`, `||`, `==>`, `<==>`, `if`; a quantifier whose body is a literal → the literal.

Where, with which `V`:
- each quantifier, innermost first, `V` = its bound variables; all or nothing;
- each function body, `V` = its parameters; all or nothing (Ultimate expands the body; the call sites keep the facts of
  the original body, so unused facts only remain);
- each lambda body, all terms (they have no facts at all); all or nothing; the definition's own quantifier is kept;
- not: termination lemmas and `rec` definitions (the checker reads their form; they are dropped or asserted).

### 3.2 Dependent datatype terms (the extended rule)

A datatype term of `V` in an expression: an application of a constructor, tester, selector, `D$tag` or `D$size` that
mentions `V`; an equality with a nullary constructor whose other side mentions `V` (an enum's fact); an application
of a function whose result type has a datatype and that mentions `V`; an application of a function with a body that
has a datatype term of its parameters, to arguments that mention `V` (Ultimate expands it); a variable of `V` whose
type has a datatype (the existing rule). Because the exporter writes facts for every datatype term it prints, every
such term of `V` also shows in the guard as an argument of a tester or tag, or in an enum equality.

The checker applies the §4.4 polarity rule to a quantifier over a type without datatypes when its body (guard
included) has such a term. The message names the term.

### 3.3 Lambdas and function values

- A lambda definition whose body, after 3.1, has a datatype term (an application of a constructor, tester, selector,
  tag or size; an equality with a nullary constructor; a subterm of a datatype type other than the lambda's own
  argument and nullary constructors) is rejected: the exporter writes no facts for it.
- A function type `A -> B` whose result type `B` has a datatype is rejected (its applications get no facts).

## 4. Soundness argument

- **SAFE.** Each rewrite of 3.1 is valid in Strata's semantics (term algebra; `D$tag` the constructor index; `D$size`
  the height), and the facts are true there, so the rewritten program has the same meaning in Strata's model. A proof
  by Ultimate holds in every model of the axioms and facts, Strata's model among them.
- **UNSAFE.** A rewritten quantifier has no datatype term that depends on its variables: it needs no facts but those of
  terms that do not mention its variables, which the exporter writes as before, at the statement or the enclosing
  quantifier. Its meaning in Ultimate is therefore that of a quantifier over `int` with ground datatype terms, which
  the design accepts in every position. Quantifiers that are not rewritten and have such a term are judged like
  quantifiers over datatypes (§4.4). Lambda bodies and function values whose datatype terms would have no facts are
  rejected.
- All or nothing ensures that no fact is dropped that a remaining term needs.

## 5. Tests and measurement

- Regression tests in `trunk/examples/programs/regression/strata`: P, Q, R as SAFE (exact now) and their wrong twins
  (UNSAFE), a test per variant made exact, a test per variant newly rejected (`//#Unsupported`), and the lambda and
  function-value rejections.
- Whole regression folder before and after; every difference explained.
- Corpus: export every type-checked corpus program, rerun the plugin (print-only toolchain, as `plugin_census.py`) on
  those with datatypes and quantifiers or lambdas; report newly rejected programs and run Automizer before/after on
  every program whose Boogie the simplifier changes or that is newly rejected.
- Front ends: Solidity (`.core.st` and `.pruned.core.st`), Java, Python and Laurel files, before/after, compared with
  the CSVs' Strata verdicts.

## 6. Interaction with `strata-prune-quantifiers` (session A)

A's pipeline is `prune -> StrataDatatypeQuantifiers.expand -> StrataFunctionInliner.inline -> check`. This change
goes after A's steps and before the check. A's `Simplifier` is the special case of 3.1 for constructor terms of fresh
variables; after the merge the two can share one simplifier. A's inliner inlines functions whose body has a quantifier
over a datatype; it should also inline those whose body has a quantifier that 3.2 judges, so that such quantifiers are
judged where they are used instead of in both polarities.
