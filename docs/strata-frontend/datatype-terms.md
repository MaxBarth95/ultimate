# Datatype terms of bound variables, lambdas and function values

Status, 22 December 2026. Branch `strata-datatype-terms` (on `188318020d`, step 15). Plan:
`plans/strata-datatype-terms.md`. The gap was found by session A (`strata-prune-quantifiers`, `pruning.md`, "A gap
found on the way, not fixed").

## 1. The bug

The exporter states what a datatype means only for the terms a program mentions (exporter README, "Datatype facts").
The facts of a term that mentions a bound variable `x` guard the quantifier's body:

```
forall x :: F(x) ==> B(x)        exists x :: F(x) && B(x)
```

In Strata's semantics `F(x)` holds for every `x`. In Ultimate the constructors, testers and selectors are uninterpreted
and `F(x)` is only a guard, so a model may make it false. LIMITATIONS.md §4.4 rejects the two dangerous combinations
for quantifiers *over* datatypes. The same holds whatever the type of `x`, as soon as the body has a datatype term of
`x`:

| Position of the quantifier | What goes wrong |
|---|---|
| existential force where proved (`exists` in an `assert`, invariant, `ensures` the body proves, `requires` at a call; `forall` under a negation there; values, conditions and function bodies count as both) | Ultimate must derive `F(w)` for the witness `w`, which the facts do not give: false counterexample |
| universal force where assumed (`forall` in an `assume`, `axiom`, `free requires`, the `requires` a body assumes, an `ensures` callers assume; `exists` under a negation there) | a model makes `F` false everywhere, the assumption constrains nothing, the code after it stays reachable: false counterexample |
| existential force where assumed, universal force where proved | accepted, as in §4.4 |

Two more places have datatype terms without any facts:
- **lambda bodies**: `printLambda` drops the facts of the body; the plugin's beta-reduction and the solver's instances
  of the definition put the body's terms into the program without facts;
- **applications of function values**: `$apply(f, a)` gets no `noteTerm`, so a result of a datatype type has no facts.

None of these gives a wrong SAFE: facts are only assumed or used as guards, and they are true in Strata's model, so
missing or guarded facts only add models. All give wrong UNSAFE verdicts. Reproduced with the step-15 plugin, every
program verified by `strata verify` unless marked:

| Program | Step 15 | Now |
|---|---|---|
| `assert exists v : int :: Point..x(MkPoint(v, 0)) == a` | UNSAFE | SAFE (exact) |
| `assume forall v : int :: !(Point..x(MkPoint(v, 0)) == a); assert false` | UNSAFE | SAFE (exact) |
| `assume forall v, w : int :: MkPoint(v, w) == p; assert false` | UNSAFE | SAFE (exact) |
| tester of a constructor term in an `exists` | UNSAFE | SAFE (exact) |
| `exists v :: List..head(List..tail(Cons(0, Cons(v, Nil())))) == a` (recursive type, size facts) | UNSAFE | SAFE (exact) |
| `if` on a tester in an `exists`; `!(forall ...)` in an `assert` | UNSAFE | SAFE (exact) |
| `forall` in a `requires` of a procedure with a body; `exists` in an `ensures` | UNSAFE | SAFE (exact) |
| `assume forall v :: !(Point..x(MkPoint(v, 0)) == v)`; uninterpreted `g` of constructor terms | UNSAFE | SAFE (exact) |
| function `k(v) := Point..x(MkPoint(v, 0))` applied in an `exists`; function whose body is the `exists` | UNSAFE | SAFE (exact) |
| `(fun z => Point..x(MkPoint(z, 0)))(3) == 3` | UNSAFE | SAFE (exact) |
| `axiom forall v : int :: f(v) == MkPoint(v, v)` with `f : int -> Point` uninterpreted | UNSAFE | rejected |
| `assume forall i :: List..isNil(m[i]) && List..isCons(m[i])` (Strata: unknown) | UNSAFE | rejected |
| the same with `h(v) : List` uninterpreted (Strata: unknown) | UNSAFE | rejected |
| `exists v :: Point..x(k2(v)) == a`, `k2(v) := MkPoint(v, 0)` (a function with a datatype result) | UNSAFE | rejected |
| `assert Point..isMkPoint(f(3))` with a parameter `f : int -> Point` | UNSAFE | rejected |
| lambda `fun z => MkPoint(z, a)` stored and applied; lambda reading `p : Point`; lambda with enum terms | UNSAFE | rejected |
| `assume exists v :: ...`, `assert forall v :: MkPoint(v, 0) == p ==> Point..x(p) == v` | SAFE | SAFE |

## 2. The change (plugin only)

A new class `StrataDatatypeTerms` and three hooks:
- `StrataCoreSource` calls `StrataDatatypeTerms.simplify` before `StrataSupportChecker.check`;
- `StrataSupportChecker.checkWitnesses` applies the §4.4 polarity rule to a quantifier over a type without datatypes
  whose body has a datatype term of its variables (`dependentTerm`), with a message naming the term;
- `StrataSupportChecker.run` rejects lambda definitions whose body has a datatype term (`lambdaBodyTerm`), and, if the
  program applies a function value at all, function types whose result is a datatype
  (`functionTypesWithDatatypeResult`).

**Simplification.** On constructor terms that mention a variable of the set `V`:
`sel_j(C(a))` to `a_j` (a selector of another constructor stays: arbitrary in SMT-LIB), `isC(C(a))` to `true`,
`isC'(C(a))` to `false`, `D$tag(C_i(a))` to `i`; the exporter's size facts `D$size(C(a)) >= 0`, `>= 1` (if `C` has a
field of type `D`) and `D$size(C(a)) > D$size(a_j)` (field `j` of type `D`) to `true`; `C(a) == C(b)` to the
equalities of the fields, `C(a) == C'(b)` to `false`; `C(a) == t` to `isC(t) && sel_1(t) == a_1 && ...` if no field of
`C` has a datatype type other than an enumeration; syntactically equal sides, integer literal comparisons, literal
truth values, and a quantifier over a literal body. It is applied
- to each quantifier over types without datatypes, innermost first, with `V` its variables,
- to each function body, with `V` its parameters,
- to each lambda body, on all terms (its terms have no facts at all),

and kept **only if** the formula had a datatype term of `V` and has none afterwards ("all or nothing"). Otherwise the
formula stays as the exporter wrote it, and the checker judges it. Triggers of a rewritten quantifier are dropped.
Termination lemmas and `rec` definitions are not touched (the checker reads their form).

All or nothing is needed: the facts of `C(a)` say what its selectors give, and rewriting `sel(C(a))` inside them
turns them into `a == a`. That is harmless only if `C(a)` is gone afterwards. `assert forall v :: Cons(v, l) == p ==>
List..head(p) == v` needs `List..head(Cons(v, l)) == v` from its guard, since the equality cannot be split (the field
`tail` is recursive); rewriting only the guard would make the assertion unprovable.

**Dependent datatype term** of `V`: an application of a constructor, tester, selector, tag or size that mentions `V`;
an equality with a nullary constructor whose other side mentions `V` (an enumeration's fact); an application of a
function whose result type is a datatype, or of a function with a body that has such a term of its parameters
(Ultimate expands it), that mentions `V`; a variable of `V` whose type has a datatype. Every datatype term the exporter
prints gets facts, so every such term of `V` also shows in the guard as an argument of a tester or tag, or in an
enumeration's equality; a map value `m[i]` is found that way.

## 3. Why it is sound

- **SAFE.** Each rewrite holds in Strata's semantics (term algebra; `D$tag` the constructor index; `D$size` the height,
  as the exporter already assumes for every constructor term). The rewritten program means the same in Strata's model,
  which satisfies all facts and axioms, so a proof by Ultimate holds there.
- **UNSAFE.** A rewritten quantifier has no datatype term of its variables, so it needs no facts but those of terms
  that do not mention them, which the exporter writes at the statement or the enclosing quantifier as before: it is a
  quantifier over `int` with ground datatype terms, which the design accepts in every position. A quantifier that keeps
  such a term is judged by the §4.4 rule. Lambda bodies and function values whose terms would have no facts are
  rejected.

## 4. Measurement

Same Automizer copy as the other sessions (`UAutomizer-head15`, with the FunctionInliner fix), 60 s, at most 2 runs at
a time on a shared, heavily loaded machine (load 10-31 on 8 cores).

**Regression folder** (`trunk/examples/programs/regression/strata`, 131 files before, 146 with the first 15 new
ones; `dt_term_enum_field` and its twin, added last, are SAFE and UNSAFE before and after):

| | rejected | SAFE | UNSAFE | syntax / type error |
|---|---|---|---|---|
| before (131 files) | 30 | 55 | 42 | 2 / 2 |
| after (146 files) | 36 | 60 | 46 | 2 / 2 |

All 131 old files keep their verdict. The only other difference: `unsupported_heap_api` (rejected for type parameters
anyway) gets further messages for lambdas and a quantifier with datatype terms. The 15 new files get their expected
results: `dt_term_exists`, `dt_term_forall_assumed`, `dt_term_constructor_eq`, `dt_term_variants`, `dt_term_lambda`
SAFE (all UNSAFE with the step-15 plugin, all verified by Strata); their `_wrong` twins UNSAFE (Strata: fail, or a
solver timeout for `dt_term_constructor_eq_wrong`, whose violation is real with `p == MkPoint(0, 1)`); the six
`unsupported_*` files rejected with the expected message.

**Corpus.** The change only acts on programs with datatypes: 426 of the 2631 programs that `strata verify
--type-check` accepts have `datatype` in their text or need `--heap-api on`. Plugin only (print-only toolchain, as
`eval/plugin_census.py`), before and after: 169 accepted before, 169 after; **no program is newly rejected**, no
verdict-relevant change elsewhere. 72 rejected programs get further messages (new reasons in programs rejected anyway:
lambda bodies with datatype terms in the heap fixtures, quantifiers over `int` with constructor terms in programs with
polymorphic datatypes). The simplifier changes the Boogie of 3 accepted programs (`e_bac5134b00`, `e_d4372a4cec`,
`e_f7f390c953`: function bodies like `Hidden..n(H(x))` and `Box..v(MkBox(x))` become `x`); Automizer: SAFE before and
after, Strata: all pass. A first version rejected every function type with a datatype result; it rejected 2 programs
(`LambdaHigherOrderTests.lean` `treeThroughFunctionPgm`, `treeThroughFunctionTwoGoalsPgm`: a field `kids : int ->
Tree` that is never applied), so the rule now applies only when the program applies a function value (`$apply`).

**Front ends.**
The 270 Core files of the front ends (Solidity 114, Java 14, Python 106, Laurel 36,
including the `.pruned` variants), plugin only: 45 accepted, 213 rejected, 12 syntax errors, exactly as in the step-15
columns of `eval/frontends*.csv`. In no accepted file does the simplifier change anything; it rewrites one formula in
each Python file, which is rejected for other reasons. So no front-end verdict changes.

## 5. Not fixed

- **Functions with a datatype result applied to a bound variable** (`exists v :: Point..x(k2(v)) == a` with
  `k2(v) := MkPoint(v, 0)`) are rejected. Inlining such bodies into the quantifier before simplifying would make them
  exact; it needs capture-free substitution (A's `StrataFunctionInliner` has one).
- **Datatype terms that are not constructor terms** (`f(v)` uninterpreted, `m[i]`, a datatype bound variable) are
  rejected where §4.4 rejects quantifiers over datatypes. Only a model-based argument or quantified axioms (step 6:
  no finite model) could do better.
- **The exporter** could write the facts of `$apply` results (`noteTerm`) and of terms in lambda bodies at the
  places where the plugin instantiates them; the plugin rejects these cases instead. The exporter is unchanged.
- **Mutual blocks**: the size fact `D$size(C(a)) > E$size(a_j)` for a field of another type `E` of the block is not
  evaluated (the plugin does not know the blocks); such a quantifier stays and is judged by the rule.

## 6. Interaction with `strata-prune-quantifiers` (session A)

The two branches touch the same line of `StrataCoreSource` (the argument of `StrataSupportChecker.check`); the merge
is `reached = StrataReachability.pruneAndExpand(unit, ...)`, then `StrataDatatypeTerms.simplify(reached, map)`, then
the check. Measured on a scratch merge of both branches (conflict resolved this way): the 34 regression files that
either branch adds or changes all get their expected result (A's `dt_expand_*`, `prune_*`, `inline_*`,
`heap_api_pruned*` and changed `unsupported_*`, and the 15 files of this branch). A deletes `unsupported_heap_api`.

- A's `StrataDatatypeQuantifiers` expands quantifiers over non-recursive datatypes and has its own simplifier for
  constructor terms of its fresh variables; this one generalises it to any constructor term of any bound variable. After
  the merge, A's expansion runs first; the quantifiers it leaves are simplified here. The two simplifiers could share
  code later.
- A's `StrataFunctionInliner` inlines functions whose body has a quantifier over a datatype, so that the checker judges
  it where it is used. A function whose body has a quantifier over `int` that the new rule judges is still judged in
  both polarities; extending the inliner's condition to `dependentTerm` would treat both alike.
