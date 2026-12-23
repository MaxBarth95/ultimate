# The six front-end branches combined

Branch `strata-frontends-merged` merges six branches into `strata-lambdas` (`188318020d`), all written to make the
programs of `python.md` and `other-languages.md` reach Ultimate:

| Task | Branch | What it does | Doc |
|---|---|---|---|
| A | `strata-prune-quantifiers` | checks only what the program reaches; expands datatype quantifiers where exact; inlines functions whose body quantifies over a datatype | `pruning.md` |
| B | `strata-overapprox` | over-approximates strings, symbolic `rec` applications and datatype axioms, with a flag that turns a counterexample through them into unknown | `OVERAPPROX.md` |
| C | `strata-late-axioms` | gives an axiom after a procedure or lemma Strata's scope instead of rejecting it | `AXIOM-SCOPE.md` |
| D | `strata-solidity-crashes` | fixes two crashes of Ultimate's Boogie handling (`{:const_array}` in axioms, alternating quantifiers) | `solidity-crashes.md` |
| E | `strata-loop-invariants` | optionally cuts loops at their invariants (off by default) | `LOOP-INVARIANTS.md` |
| F | `strata-datatype-terms` | fixes wrong UNSAFE verdicts from datatype terms of bound variables of other types | `datatype-terms.md` |

## Order in the plugin

`StrataCoreSource` runs, after parsing the exporter's Boogie: pruning (A) → datatype-term simplification (F) → support
check with over-approximation (B, F's wider witness rule) → over-approximated axioms dropped, lambdas encoded, flags
inserted (B) → axiom scope (C) → location relocation → optional loop cut (E). D is in `Library-ModelCheckerUtils`.

## Tests that changed meaning when combined

Four regression tests tested one branch's behaviour that another branch changes; each was adjusted, not the code:

- `overapprox_datatype_axiom_wrong`, `overapprox_string_quantifier` (B): their claims did not mention the axiom's
  function, so pruning (A) dropped the axiom and the (correct) result was UNSAFE. The claims now mention it.
- `prune_reached_by_axiom` (A): the string axiom it reaches is over-approximated (B), so the result is unknown instead
  of a rejection.
- `unsupported_dt_term_axiom` (F), renamed `overapprox_dt_term_axiom`: B drops the axiom instead of rejecting it.

With these, all 182 files of `regression/strata` and the 12 of `regression/strata/loopcut` (with
`AutomizerBpl-CutLoops.epf`) give their expected result, `//#Result` and `//#NotInResult` lines included.

## The front ends' programs as written

The 142 Core files of `python.md` and `other-languages.md`, as the front ends wrote them (not pruned by hand),
`AutomizerBpl.epf`, 60 s, at most 2 runs at a time (load 5-11 on 8 cores); every TIMEOUT and ERROR was run a second
time, and the table counts the second run. Results per program: `eval/frontends-combined.csv`. Before: the step-15
plugin, from `eval/frontends*.csv`.

| Files | Run | SAFE | UNSAFE | UNKNOWN | TIMEOUT | ERROR | rejected | syntax error |
|---|---|---|---|---|---|---|---|---|
| Solidity (57) | before | 0 | 0 | 0 | 0 | 0 | 56 | 1 |
| | combined | 18 | 25 | 0 | 5 | 5 | 3 | 1 |
| Laurel (18) | before | 0 | 0 | 0 | 0 | 0 | 18 | 0 |
| | combined | 9 | 5 | 2 | 1 | 0 | 1 | 0 |
| Java (14) | before | 7 | 3 | 0 | 2 | 0 | 0 | 2 |
| | combined | 7 | 3 | 0 | 2 | 0 | 0 | 2 |
| Python (53) | before | 0 | 0 | 0 | 0 | 0 | 49 | 4 |
| | combined | 0 | 0 | 0 | 0 | 0 | 49 | 4 |

**No verdict is opposite to Strata's.** Of the 34 SAFE, 33 are programs Strata verifies and one (Laurel `loop_safe`) is
inconclusive in Strata. Of the 33 UNSAFE, 30 are at checks Strata fails; Laurel `loop_unsafe` is inconclusive in
Strata (known, `python.md`), Solidity `loop_unsafe` and `fixed_arrays` unknown (both real violations,
`solidity-crashes.md` and `other-languages.md`). The 2 UNKNOWN are Laurel's string programs (B).

**TIMEOUT.** Java `LoopSafe`, `GaussianSum`, Solidity `loop_safe`, `control_flow`, `loop_invariant` are loops with
invariants: E's cut is off in these settings (`LOOP-INVARIANTS.md`). Also Solidity `ignored_annotations`,
`in_contract_invariant` and Laurel `test_bitvector_types`.

**ERROR.** Solidity `b3_token`, `b5_escrow`, `b6_erc20`, `sum_token`: `SMTLIBException: Not enough levels on assertion
stack`, thrown when the toolchain timeout kills z3 (the log shows the timeout first); these are timeouts that Ultimate
reports as errors. `b2_counter`: z3 runs out of its 1 GB (`-memory:1024`) after 16 s, both runs.
Since task H (branch `strata-ultimate-bugfixes`) the four end as Ultimate's timeout result. `b2_counter` is not an
encoding blow-up: a 2.7 KB query whose `forall` over the uninterpreted `Heap` sort (no SMT datatypes, LIMITATIONS
§4.3) makes z3's instantiation grow to its limit (`plans/strata-ultimate-bugfixes.md`, bug 6).

**Rejected.** Solidity `internal_calls`, `modifiers`, `virtual_functions`: a caller assumes a callee's frame condition,
a `forall` over `Composite` in an assumption (witness rule, `pruning.md`). Laurel `test_generic_opaque`: a polymorphic
procedure.

## Python: still rejected, for one reason none of the branches covers

**Update (task G, branch `strata-rec-function-params`, `rec-function-params.md`):** the rejection came from the
termination lemmas of `List_map` and `List_filter`, not from their definitions (pruning drops those; nothing the
programs reach mentions the functions). The lemmas quantify over the function-typed parameter `f`, which they apply
at most to one argument, and the plugin now eliminates such a variable exactly (Ackermann's reduction). No Python
program is rejected any more: of the 53, 11 SAFE, 14 UNKNOWN, 22 TIMEOUT, 2 ERROR, 4 exporter errors, no verdict
opposite to Strata's. The text below is the state before.

All 49 Python programs are rejected for the same two declarations of Strata-Python's prelude:

```
rec function List_map (@[cases] l : ListAny, f : Any -> Any) : ListAny { ... f(ListAny..head!(l)) ... };
rec function List_filter (@[cases] l : ListAny, f : Any -> bool) : ListAny { ... };
```

Strata writes a termination lemma for every `rec` function (`lemma$List_map_terminates_0`, a procedure with a check), so
pruning (A) keeps it and the function, correctly: Strata checks that lemma too. The exporter writes the definition as
`axiom forall l: ListAny, f: arrow Any Any :: List_map(l, f) == ...`, which the plugin rejects twice: a quantifier over
a function type (step 15, `LAMBDAS.md`), and a function value whose result has a datatype (F). This is the case even
for `arith_safe`, which uses no list. B's over-approximation of symbolic `rec` applications does not reach it, because
the rejection is about the definition's quantifier, not an application.

Ways out, not tried: over-approximate (drop) the definitions of `rec` functions with a function-typed parameter, flagged
as in B (their termination lemmas are Strata's own obligations about the prelude, not about the program); or let pruning
treat termination lemmas of functions the program does not otherwise reach as not reached, which drops a check that
Strata makes and would have to be reported.
