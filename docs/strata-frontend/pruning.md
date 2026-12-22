# Pruning, datatype quantifier expansion and inlining in the plugin

Status, 21 December 2026. Branch `strata-prune-quantifiers` (on `188318020d`, step 15). Plan:
`plans/strata-prune-quantifiers.md`.

The plugin now runs three steps on the exporter's Boogie, before `StrataSupportChecker`:

```
parse Boogie -> StrataReachability.prune -> StrataDatatypeQuantifiers.expand -> StrataFunctionInliner.inline
             -> StrataSupportChecker.check -> StrataLambdaEncoder.encode -> relocate
```

**Result** on the front ends' programs as written: Solidity goes from 0 to 53 of 57 programs past the plugin (19
decided, 35 stopped by Ultimate's `$mapConst` error), Laurel from 0 to 13 of 18 (all 13 decided), Python stays at 0
of 53, Java at 12 of 14 (unchanged). No verdict is opposite to Strata's. Details in "Measurement" below.

All three are new classes; `StrataCoreSource` calls them through `StrataReachability.pruneAndExpand` (one hook).
`StrataSupportChecker` is unchanged: what it rejects in the reached program it still rejects.

## 1. Only what the program reaches is checked (`StrataReachability`)

Strata's front ends (Laurel, Python, Solidity) write large preludes. Before, the plugin rejected every program of
these front ends for prelude declarations it never uses: strings, `$MapEntry` with type parameters, polymorphic
functions and procedures (`other-languages.md`, `python.md`).

**Roots.** What Ultimate verifies:
- every procedure with a body that has a check: an `assert` (also the exporter's generated ones: preconditions of
  operators and functions, measures, lemmas), a non-free `ensures`, a non-free loop invariant, a call of a procedure
  with a non-free `requires`, or a `cover` (which the checker then rejects as before). The exporter writes every Strata
  obligation as one of these, so a procedure without one has no obligation in Strata either. Nothing with a check is
  dropped, so no verdict claims less than Strata checks;
- every axiom that mentions no declared name (`axiom false` stays).

**Edges.** A kept declaration reaches what it mentions: functions, constants, global variables, types (also inside
map types, type arguments and signatures), called procedures (whole: contract and body). A datatype is one unit: its
type, constructors, testers, selectors, `D$tag`, `D$size`. An **axiom** is kept as soon as it mentions anything kept,
a type included, and then reaches all it mentions; this is iterated to a fixpoint. Definitions are keyed to what they
define: a lifted lambda's `{:strata_lambda_def}`, a `rec` function's `{:strata_rec_def}`, `{:strata_rec_value}` and
`{:strata_rec_no_value}` are kept exactly when the lambda or function is.

**Why no verdict changes.** Let `K` be the kept declarations, `D` the dropped ones. By the closure, no axiom of `D`
mentions a function, constant or type of `K`; they share only Boogie's built-in types, which every model interprets
alike. Functions, constants and procedures of `D` occur nowhere in `K`.
- SAFE: dropping axioms only adds models, and the kept code is the same with the same checks, so a proof for `K` is
  a proof for `K ∪ D`.
- UNSAFE: a model of `K` extends to `K ∪ D` by interpreting the symbols of `D` as in any model of `D` alone, since the
  two share only built-in types. So a counterexample for `K` is one for `K ∪ D`, **provided the dropped axioms have a
  model at all**. If they contradict each other, every check holds vacuously in Strata. This is the one assumption;
  the plugin reports it as an info result ("Dropped N axioms the program does not reach") whenever it drops an axiom.
  Strata's own `--remove-irrelevant-axioms` (off by default) makes the same assumption, and reports `sat` as unknown
  because of it.
- Shared types: an axiom about unreached functions can still constrain a reached type (`forall x, y : T :: inj(x) ==
  inj(y) ==> x == y` with `inj : T -> bool` allows at most two values). Types count as mentions, so it is kept.
- Definitions: a definition of a dropped function or lambda constrains only that function, and any model of the rest
  extends by choosing it as defined (`rec` functions terminate, Strata checks this).
- The rule "axiom after the first procedure" is checked on the pruned program. The rule exists because a Strata axiom
  does not apply to the procedures before it; a dropped procedure has no checks.

Strata's rule (`Strata/Transform/IrrelevantAxioms.lean`) is per goal over the function call graph and treats the
result as possibly incomplete. Ours is per program and closed under types: it keeps more, and needs no re-check.

## 2. Quantifiers over non-recursive datatypes (`StrataDatatypeQuantifiers`)

In Strata every value of a datatype is built by exactly one constructor, so

```
forall x : D, rest :: B   is   AND_i  forall rest, y_i :: B[x := C_i(y_i)]
exists x : D, rest :: B   is   OR_i   exists rest, y_i :: B[x := C_i(y_i)]
```

with fresh `y_i` for the fields of `C_i`. For a datatype of nullary constructors (an enumeration) this is a
conjunction or disjunction without quantifier. It is repeated for fields of datatype types; recursive datatypes
(those with `D$size`), datatypes with type parameters, and fields with function types are not expanded.

**Only where it is exact.** In Ultimate a datatype is an uninterpreted type with the exporter's facts for the terms
the program mentions; the facts of a term that mentions a bound variable only guard the quantifier body. The first
version put the facts of `C_i(y)` as such a guard. That was not exact: `assert exists p : Point :: Point..x(p) == a &&
...` became `exists y1, y2 :: G(MkPoint(y1, y2)) && ...`, and Ultimate cannot prove the guard for any witness, so it
reported UNSAFE where Strata passes. A bound variable `x` is therefore expanded only if, afterwards, no datatype term
depends on a fresh variable, so that no facts are needed:
- before: the body uses `x` only through selectors and constructors; no other datatype term in it (an argument of a
  tester, selector, tag or constructor, or a side of an equality with a nullary constructor) depends on `x` or on a
  bound variable of a type without datatypes;
- the substitution is simplified: testers, selectors and tags of the new constructor terms and of nullary constructors
  are evaluated; equalities between constructor terms are decided or split into the fields; `C(y) == t` becomes
  `isC(t) && sel_1(t) == y_1 && ...` (fields of built-in, uninterpreted or enumeration types only); literal truth values
  are propagated;
- after: no tester, selector, tag or constructor is applied to a term with a fresh variable, and every fresh variable
  of a datatype type has been expanded in turn.

Each step holds in Strata's semantics (term algebra), and the result has no datatype term that needs facts beyond
those the exporter writes for mentioned terms, so its meaning in Ultimate is its meaning in Strata. Otherwise the
quantifier is left as it is, and the checker's witness rule (LIMITATIONS.md §4.4) judges it as before.

Examples: `forall c : Color :: m[c] > 0` becomes `m[Red] > 0 && m[Green] > 0 && m[Blue] > 0`; `exists p : Point ::
Point..x(p) == a && Point..y(p) > a` becomes `exists p$x, p$y : int :: p$x == a && p$y > a`. Not expanded:
`forall p : Point :: f(p) >= Point..x(p)` (`f(MkPoint(p$x, p$y))` would need facts), and Solidity's frame condition
(`readField($heap, o, f)` and the map index `MkComposite(r, T)`).

Triggers of an expanded quantifier are dropped (they mention `x`); the definition of a lifted lambda keeps its own
quantifier, which `StrataLambdaEncoder` reads; termination lemmas and `rec` definitions are left as they are.

## 3. Functions whose body quantifies over a datatype (`StrataFunctionInliner`)

The checker judges a function body in both polarities, because Ultimate expands the body wherever the function is
applied. A `forall` over a datatype in a function body is therefore rejected even if every application is in a
position where the witness rule accepts it. Strata-Solidity writes every frame condition this way:

```
function f$post2$asFunction($heap, self, ..., $heap$out) : bool {
  forall $modifies_obj : Composite :: forall $modifies_fld : Field ::
    (if allocated($modifies_obj) && $modifies_obj != self then readField($heap, ...) == readField($heap$out, ...) else true)
}
...
assert {:label "assert(291)"} f$post2$asFunction($inputCopy1, ..., $heap);
```

`StrataFunctionInliner` does first what Ultimate's FunctionInliner does later anyway: every application of a function
whose body (after part 2) still has a quantifier over a datatype becomes the body with the arguments substituted
(simultaneously, without capture), and the function is dropped; functions that apply an inlined function are inlined
in turn (bodies are not recursive). The checker then judges each quantifier where it is used, with the existing rule:
asserted it is accepted, assumed it is rejected as before. No new formula is accepted that the checker would reject
if the program had been written with the bodies inlined.

## Measurement: the front ends' programs as written

Every Core file of `other-languages.md` and `python.md` as the front end writes it (not pruned by hand), through the
plugin before (step 15, `188318020d`) and after this branch; same Automizer copy otherwise (`UAutomizer-head15`, which
has the FunctionInliner fix of `test_comparisons`), 60 s, at most 2 runs at a time on a shared and heavily loaded
machine (load 35 on 8 cores). Every timeout was run a second time and timed out again.

| Files | Rejected | SAFE | UNSAFE | TIMEOUT | ERROR | Syntax error |
|---|---|---|---|---|---|---|
| Solidity, 57, before | 56 | 0 | 0 | 0 | 0 | 1 |
| Solidity, after | **3** | **4** | **12** | 2 | **35** | 1 |
| Solidity, pruned by hand (`other-languages.md`) | 34 | 4 | 6 | 2 | 10 | 1 |
| Laurel, 18, before | 18 | 0 | 0 | 0 | 0 | 0 |
| Laurel, after | **5** | **8** | **4** | 1 | 0 | 0 |
| Laurel, pruned by hand (`python.md`) | 7 | 5 | 5 | 1 | 0 | 0 |
| Python, 53, before | 49 | 0 | 0 | 0 | 0 | 4 |
| Python, after | 49 | 0 | 0 | 0 | 0 | 4 |
| Java, 14, before | 0 | 7 | 3 | 2 | 0 | 2 |
| Java, after | 0 | 7 | 3 | 2 | 0 | 2 |

No UNKNOWN in any run. The plugin's own steps take under 0.4 s per program; it keeps 15 to 196 of the 584 to 1094
declarations of a Solidity program, 12 to 56 for Laurel, 133 to 269 for Python, 20 to 25 for Java.

**Agreement with Strata.** No verdict is opposite to Strata's. Every SAFE is a program Strata verifies, except Laurel
`loop_safe` (Strata inconclusive, known from `python.md`). Every UNSAFE names an assertion that `strata verify` on the
same Core file reports as failed or unknown: the 6 Solidity programs newly decided (`argument_effects` at
`assert(559)`, `axiom_isolation` at `assert(729)`, `fixed_arrays` at `assert(317)`, `incr_decr` at `assert(866)`,
`memory_arrays` at `assert(899)`, `short_circuit` at `assert(709)`) were checked this way. `fixed_arrays` is
inconclusive in Strata; its `assert(317)` is the contract invariant `slots.length == 0`, which the source comment
says is false at deployment, so the violation is real. Laurel `loop_unsafe` is as in `python.md`.

**Solidity.** The 34 programs rejected for the frame condition are accepted: 81 frame functions in 34 programs are
inlined, and each is asserted. 31 of them now stop with Ultimate's internal error `AssertionError: No corresponding
IProgramFunction for ($mapConst1 ...)` (or `$mapConst2`) in the ICFG builder, as 4 programs did in the hand-pruned run
(`environment`, `forall_frame`, `loop_conditions`, `zero_defaults`): all 35 errors are this one, which hides the
verdicts of these programs (session D's subject). The 6 other programs that stopped with an exception in the
hand-pruned run (`alternating quantifiers not yet implemented`: `argument_effects`, `fixed_arrays`, `incr_decr`,
`memory_arrays`, `short_circuit`; `$mapConst1`: `axiom_isolation`) no longer reach the construct and are UNSAFE as in
Strata. The plugin keeps less than the hand pruning did (`argument_effects`: 45 of 740 Boogie declarations, against
89 of 662 Core declarations), since it starts from the procedures with checks only. 3 programs are still rejected:
`internal_calls`, `modifiers`, `virtual_functions` call a function whose frame condition the caller assumes, a
`forall` over `Composite` in an assumption (witness rule).

**Laurel.** 13 of 18 decided. `frame_used_writer` and `frame_unused_writer` (frame condition in a function body) are
SAFE, as in Strata. Still rejected: strings (`test_strings`, `test_strings_loop`, `test_strings_mixed`,
`non_ascii_unused_local`) and the polymorphic procedure of `test_generic_opaque`.

**Python.** Still all rejected: every program reaches strings, a `forall` over `Any -> Any` (function type), a
`forall` over the recursive `Any` in an axiom, and an axiom after a lemma Strata generates; 47 also a `rec` function
applied to non-ground arguments. Pruning removes the polymorphic, set and sequence parts of the prelude, but not one
of these.

**Java.** jverify's prelude has nothing the plugin rejects, so nothing changes.

**Part 2 on the corpus.** No quantifier of the 142 files is expanded. Solidity's `$modifies_fld : Field` ranges over
an enumeration, but the body applies the `$Box` tester to `readField($heap, o, f)`, a datatype term of the bound
variable that the exact rule refuses (expanding it would leave the facts of `readField($heap, o, C)` as a guard, which
is the gap described next). The frame is handled by part 3 instead. Part 2 decides the programs of its tests.

## A gap found on the way, not fixed: datatype terms of a bound variable of another type

The exporter guards a quantifier body with the facts of the datatype terms that mention the bound variable. The witness
rule only looks at quantifiers *over* datatypes. So a quantifier over `int` whose body builds a datatype term from the
bound variable gets the same problem as one over a datatype, without being rejected. Three programs that Strata
verifies, on which the step-15 plugin (and this branch) report UNSAFE:

```
datatype Point { MkPoint(x : int, y : int) };
procedure P(a : int) { assert [ex]: exists v : int :: Point..x(MkPoint(v, 0)) == a; };
procedure Q(a : int) { assume forall v : int :: !(Point..x(MkPoint(v, 0)) == a); assert [unreach]: false; };
procedure R(p : Point) { assume forall v : int, w : int :: MkPoint(v, w) == p; assert [unreach]: false; };
```

These are wrong UNSAFE verdicts (an `exists` proved, a `forall` assumed). A fix is to extend the witness rule to any
quantifier whose body has a datatype term that depends on its bound variables, or to simplify selectors and testers
of constructor terms in the exporter. It changes what the checker accepts on the whole corpus, so it is left for a
separate change.

## Tests

In `trunk/examples/programs/regression/strata`, each with Strata's verdict in the header:

| Test | Expected | What it shows |
|---|---|---|
| `prune_unused_prelude`, `_wrong` | Safe, Unsafe | an unused string function, polymorphic datatype, axiom and check-free polymorphic procedure are dropped |
| `prune_reached_by_axiom` | Unknown (strings over-approximated; Unsupported with over-approximation off) | an axiom about a reached function is kept and reaches its string function |
| `dt_expand_enum`, `_wrong` | Safe, Unsafe | `forall` over an enumeration in a function body used in `requires` and `ensures` |
| `dt_expand_record`, `_wrong` | Safe, Unsafe | `forall` assumed and `exists` proved over a record; `p == q` |
| `dt_expand_not_exact` | Unsupported (witness rule) | `f(p)` in the body: not expanded |
| `inline_frame`, `_wrong` | Safe, Unsafe | the Solidity frame condition in miniature, proved |
| `inline_frame_assumed` | Unsupported (witness rule) | the same frame, assumed by a caller of a procedure without body |

`unsupported_datatype_exists_ensures` and `_exists_invariant` used the non-recursive `Option` to test the witness rule;
they now use `List`. With `Option`, both are SAFE after this change, as in Strata.

Existing tests that no longer reached their unsupported construct after pruning were changed so that they do:
`unsupported_axiom_after_check` (a procedure uses `wf`), `unsupported_rec_no_params` (a procedure applies `c`; without
it, only `c`'s termination lemma is checked, and fails, as in Strata), `unsupported_type_params` (a procedure with a
check uses `U`). `unsupported_heap_api` became `heap_api_pruned` (Safe) and `heap_api_pruned_wrong` (Unsafe): a heap
write and read no longer reach the unsupported parts of the elaborated heap. `unsupported_datatype_quant_in_function`
is now rejected where the inlined body is used under a negation, with that message.

**Regression folder**, before and after (131 files before, 143 after, 60 s): no verdict changed except the four tests
above before they were adjusted (`unsupported_axiom_after_check` SAFE, `unsupported_heap_api` SAFE,
`unsupported_rec_no_params` UNSAFE, `unsupported_type_params` SAFE, each agreeing with `strata verify`); after the
adjustment they are rejected again with their `//#Result` messages, and the 12 new tests give their expected verdicts.
The 4 `//#SyntaxError` tests give a syntax or type error, as before.
