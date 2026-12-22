# Over-approximating instead of rejecting: strings, symbolic `rec` applications, datatype axioms

Status, 21 December 2026: implemented in the plugin (`StrataOverapproximator`, branch `strata-overapprox`), measured
below. Plan: `plans/strata-overapprox.md`.

## Question and answer

Strata-Python writes every value as the datatype `Any` and every operator as a function over it (`python.md`, "Why
every Python value is `Any`"). So even an integer program brings strings, `rec` functions on symbolic arguments and
the dictionary axioms, which quantify over datatypes, into Ultimate, and the plugin rejected all 49 Python programs
for them, also with the prelude pruned. Most of these constructs sit in branches the program never takes: `x + y` on
two integers goes through `PAdd`'s int case only.

Can the plugin accept them without risking a wrong verdict? **Yes, by over-approximating and flagging.** The plugin
translates each of the three constructs to something with *more* behaviours than Strata's meaning, so a proof (SAFE)
stays sound, and it flags every place where the over-approximation could matter, so that a counterexample that could
depend on it is reported as UNKNOWN ("overapproximation of ..."), never as UNSAFE. Everything else the plugin
rejected stays rejected.

The effect is measured below. In short: on Laurel 4 programs are no longer rejected (one SAFE, one UNSAFE as in Strata, two
UNKNOWN), Solidity is unchanged, and Python gains 2 SAFE programs; the other 47 Python programs are still rejected,
for the axiom after a generated lemma (`LIMITATIONS.md` §3.4, another session). With that one check switched off for
measurement only, the plugin rejects none of the 49 Python programs that export, and gives 14 SAFE, 14 UNKNOWN, no
UNSAFE and no verdict opposite to Strata's.

## The three over-approximations

| Construct | Before | Now | Why it keeps every real execution |
|---|---|---|---|
| strings: the type `string`, string operations (`Str.Concat`, `Str.Length`, ...), string literals | rejected | `string` is an uninterpreted sort, each operation an uninterpreted function. Literals stay constants, made pairwise distinct by an injective code function: `$oa$strcode(lit_i) == i` | Strata's strings and operations are one interpretation. Distinct literals are distinct strings |
| `rec` function applied to non-ground arguments | rejected | the function stays uninterpreted, as for ground applications, with the values the exporter computed for those | the real function is one interpretation |
| an axiom whose datatype quantifier the witness rule rejects (`LIMITATIONS.md` §4.4) | rejected | preference `Datatype quantifiers in axioms`: `DROP` (default) removes the axiom, `KEEP` keeps it | a dropped axiom removes an assumption; a kept one holds in every model of the program, and the real datatypes satisfy the exporter's facts |

Regular expressions, sequences, sets, string operations that take or give a regular expression, and every other
rejection stay as they were. The preference `Over-approximate unsupported constructs` (default on) switches all of
this off and gives the rejections of step 15.

## The flag

### Ultimate's mechanism

A Boogie function with the attribute `{:overapproximation "r"}` makes Ultimate report a counterexample that passes a
statement applying it as unknown: `Expression2Term` replaces the application by a fresh variable and records `r`,
`TransFormulaAdder` puts an `Overapprox` annotation on the edge, and `CegarLoopResultReporter` reports an
`UnprovableResult` with "Reason: overapproximation of r at line n" (`regression/bpl/toolDirectives/Overapproximation.bpl`).

The over-approximated functions themselves do not get the attribute, for three reasons:
- the fresh variable is not a function: two applications to equal arguments would get different values, and the
  values of ground `rec` applications would be lost;
- under a quantifier the fresh variable does not depend on the bound variables, so `assume forall x :: f(x) == x`
  would become `exists a :: forall x :: a == x`, which is stronger: an *under*-approximation;
- in an axiom it would leave a free variable, which `Boogie2SMT` does not allow.

### Markers

Instead, each reason gets a nullary function `$oa$K` with the attribute, and the plugin inserts statements

```
assume $oa$1() && $oa$2();
```

which mean `assume true`: the program is unchanged, but every trace through such a statement is flagged. The
backtranslation hides them; the reason and its Strata line are in the UNKNOWN result.

**Where.** A *tainting occurrence* is an application of a string operation, an application of a `rec` function to
non-ground arguments, or an application of a function with a body that has a tainting occurrence (transitively:
Ultimate inlines every body).
- **Before each statement** with a tainting occurrence (assertion, assumption, assignment, call arguments, `if`
  condition). Every path to the statement passes the marker, which stands right before it in the same block.
- **Before a loop** whose condition or invariant has one.
- **Contracts:** at the start of the body of a procedure whose `requires` or `ensures` has one, and before every call
  of it.
- **Program-wide**, at the start of every procedure body, where the over-approximation can matter without a statement
  on the trace. Every trace starts at the start of a procedure body (library mode). Reasons:
  - an axiom (also a lambda definition, a constant's value or a datatype fact) with a tainting occurrence;
  - an axiom with a datatype quantifier, dropped or kept;
  - a quantifier anywhere over a type that mentions `string` (directly, in a map or as a type argument): the
    uninterpreted sort may have finitely many elements in a model, Strata's strings do not.

Example, `overapprox_string_unsafe`: the string operation is on one branch, the violation on the other.

```
procedure P(c : bool, s : string, x : int) {
  if (c) { var t : string := str.concat(s, "a"); assert [t_self]: t == t; }
  else   { assert [wrong]: x == 1; }
};
```

Ultimate gets `assume $oa$1(); t := $strata$Str$2EConcat(s, $lit1);` on the first branch, and reports UNSAFE for
`wrong`, whose counterexample passes no marker. A claim that depends on a string operation, such as
`str.len(str.concat("ab", "c")) == 4`, which fails in Strata, gets UNKNOWN: "overapproximation of string operation
Str.Length".

## Soundness

**SAFE.** Every change keeps every real execution: an uninterpreted function admits the real one as interpretation;
the facts added (distinct literals) and the kept axioms hold in every model of the Strata program; a dropped axiom
only removes an assumption; a marker is `assume true`. So every real execution is an execution of the program
Ultimate verifies, and a proof covers it.

**UNSAFE.** Ultimate reports a counterexample as a violation only if it passes no marker. Then
- there is no program-wide reason: every axiom is exact, none was dropped or kept as a datatype axiom, and no
  quantifier ranges over a type that mentions strings;
- no statement on the trace has a tainting occurrence, so the trace formula and the axioms mention no string
  operation and no `rec` function applied to non-ground arguments. Ground applications have the values the exporter
  computed, as before.

Strings occur in such a formula only through equality, literals, uninterpreted functions of the program, datatype
constructors and maps, and no quantifier ranges over them. A model of it can therefore be extended to one with
infinitely many strings (the theories involved, uninterpreted functions, arrays and arithmetic, are stably infinite),
and mapped onto Strata's strings with each literal sent to its value, which is possible because the literals are
distinct. The string operations and the over-approximated `rec` applications do not occur in the formula, so they can
be given Strata's meaning. The counterexample is then a real execution, as far as the frontend's existing argument for
datatypes goes (the datatype facts and the witness rule, `LIMITATIONS.md` §4.3-4.4).

**Status:** argued, not proved, like the other claims in `LIMITATIONS.md` §1.3. Tested by the regression files
`overapprox_*` (below), and measured: no opposite verdict on the programs below.

**Precision lost on purpose.**
- With `AutomizerBpl.epf` (stop at the first violation), a counterexample through an over-approximation does not
  end the analysis (fixed in TraceAbstraction by task H; before, a real violation elsewhere could be reported as
  UNKNOWN). `AutomizerBpl-Strata.epf` (all violations) reports every check.
- A string claim that needs the meaning of an operation (`str.len("abc") == 3`) is UNKNOWN, never SAFE.
- `DROP` loses proofs that need the dropped axiom (`overapprox_datatype_forall_axiom`); `KEEP` keeps them but brings a
  quantifier over a datatype into every solver query.

**Not chosen.**
- Confirming a flagged counterexample with `strata verify`: Strata's verdicts are modular (calls by contract, loops cut
  at invariants), so a failed Strata check is not a real execution either.
- Computing ground string operations on literals, as for `rec` functions: not needed by the programs measured.

## Regression tests

`trunk/examples/programs/regression/strata/overapprox_*`, each construct with a safe and an unsafe case; the header
of each file gives `strata verify`'s verdict.

| File | Expected | What it shows |
|---|---|---|
| `overapprox_string_safe` | SAFE | distinct literals, equal operations on equal arguments |
| `overapprox_string_unsafe` | UNSAFE | a violation on a path without a string operation |
| `overapprox_string_unknown` | UNKNOWN | a true claim that needs `Str.Concat`'s meaning |
| `overapprox_string_wrong` | UNKNOWN | its wrong twin, which fails in Strata: not UNSAFE |
| `overapprox_string_contract` | UNKNOWN | a string operation in a `requires`, flagged at the call |
| `overapprox_string_quantifier_safe` | SAFE | a proof with an axiom that quantifies over strings |
| `overapprox_string_quantifier` | UNKNOWN | a real violation, flagged program-wide by that axiom |
| `overapprox_rec_symbolic_safe` | SAFE | `sum(n) == sum(3)` from `n == 3`: the function stays consistent (Strata fails it) |
| `overapprox_rec_symbolic_unsafe` | UNSAFE | a violation on a path without the symbolic application |
| `overapprox_rec_symbolic` | UNKNOWN | `sum(n) >= 0` (was `unsupported_rec_symbolic`) |
| `overapprox_rec_symbolic_function` | UNKNOWN | the application inside a function body (was `unsupported_rec_symbolic_function`) |
| `overapprox_datatype_axiom_safe` | SAFE | a proof that does not need the dropped axiom |
| `overapprox_datatype_axiom_wrong` | UNKNOWN | a real violation, flagged program-wide by the dropped axiom |
| `overapprox_datatype_forall_axiom` | UNKNOWN | a proof that needs the dropped axiom (was `unsupported_datatype_forall_axiom`; SAFE with `KEEP`) |

`unsupported_strings` stays rejected, now for its regular expression only.

## Measurements

21 December 2026, tool copy of the frontend at 188318020d with this branch's plugin, `AutomizerBpl.epf`, 60 s, at
most 2 runs at a time on a shared, loaded machine (load around 35): times are not comparable, every TIMEOUT was run a
second time and the second verdict counts. Programs: the files of `eval/frontends.csv` and `eval/frontends-solidity.csv`,
pruned as there (`prune.py`), so that the effect of this change shows on its own. "Before" is the plugin at 188318020d.

| Programs | Run | rejected | SAFE | UNSAFE | UNKNOWN | TIMEOUT | ERROR | exporter error |
|---|---|---|---|---|---|---|---|---|
| Python, pruned (53) | before | 49 | 0 | 0 | 0 | 0 | 0 | 4 |
| | after, `DROP` | 47 | 2 | 0 | 0 | 0 | 0 | 4 |
| | after, `KEEP` | 47 | 2 | 0 | 0 | 0 | 0 | 4 |
| | after, `DROP`, axiom check off (*) | 0 | 14 | 0 | 14 | 19 | 2 | 4 |
| | after, `KEEP`, axiom check off (*) | 0 | 14 | 0 | 13 | 21 | 1 | 4 |
| of these the 8 handwritten | before / after | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| | after, axiom check off (*) | 0 | 0 | 0 | 3 | 5 | 0 | 0 |
| Laurel, pruned (18) | before | 7 | 6 | 4 | 0 | 1 | 0 | 0 |
| | after, `DROP` and `KEEP` | 3 | 7 | 5 | 2 | 1 | 0 | 0 |
| Solidity, pruned (57) | before (`eval/frontends-solidity.csv`) | 34 | 4 | 6 | 0 | 2 | 10 | 1 |
| | after, `DROP` | 34 | 4 | 6 | 0 | 2 | 10 | 1 |
| Python and Laurel, not pruned (71) | before / after, `DROP` | 67 | 0 | 0 | 0 | 0 | 0 | 4 |

(*) Measurement only, not part of this branch: a copy of the plugin with the check "axiom after the first procedure or
lemma" switched off, to see what this change gives once that rejection is lifted (another session works on it). The
`KEEP` row is a single run; its timeouts were not repeated.

**Comparison with Strata.** No verdict is opposite to Strata's in any run.
- Laurel: `non_ascii_unused_local` SAFE (Strata: success), `test_strings_mixed` UNSAFE for `assert(53)` (Strata fails
  `assert(53)` and `assert(208)`; Ultimate stops at the first violation), `test_strings` UNKNOWN (Strata: success; the
  claim needs `Str.Concat`), `test_strings_loop` UNKNOWN (Strata: inconclusive).
- Python, `test_exc_reject_typed_handler` and `test_method_param_reassign`: SAFE, Strata: success. They need no
  string and no lemma.
- Python with the axiom check off: the 14 SAFE are all proved by Strata. Of the 14 UNKNOWN, 7 are inconclusive in
  Strata too (`branch_safe`, `list_safe`, `param_safe`, `test_class_no_init`, `test_function_def_calls`,
  `test_try_except_nested`, `test_loops`); the other 7 Strata proves (`test_augadd_list`, `test_coerce_int_in_any_list`,
  `test_dict_add_key`, `test_dict_operations`, `test_list_assign`, `test_list_in`, `test_tuple_unpack`): their claims
  need `List_len`, `List_contains`, `DictStrAny_contains` or `Any_sets!` on symbolic lists, which Strata unfolds and
  this change leaves uninterpreted.
- `DROP` and `KEEP` give the same verdicts everywhere apart from timing, so `DROP` stays the default: it keeps
  quantifiers out of the solver queries.
- Unpruned files are rejected as before, now without strings among the reasons: sets, sequences, polymorphic functions
  and datatypes with type parameters remain (`python.md`).

**Python with the axiom check off, the rest.** Every Python program has the program-wide flag (its dictionary axioms
quantify over strings, and they are datatype axioms), so it can never be UNSAFE: a violation is at best UNKNOWN. 19
programs time out twice, among them 5 of the handwritten ones (`arith_safe`, `arith_unsafe`, `branch_unsafe`,
`loop_safe`, `loop_unsafe`), in the trace check's predicate computation on formulas of several hundred conjuncts; 2
(`test_bool_or`, and on the second run `test_truthiness_float`) end in `AssertionError: NNF required for sound
overapproximation` in `QuantifierOverapproximator` during quantifier elimination, an Ultimate bug (fixed in task H,
branch `strata-ultimate-bugfixes`: `test_bool_or` is SAFE).

## Limits and what is left

- Python stays rejected until the axiom after Strata's generated lemma is accepted (`LIMITATIONS.md` §3.4).
- Every Python program carries the program-wide flag, so Python programs are SAFE or UNKNOWN, never UNSAFE. Lifting it
  would need the dictionary axioms without quantifiers over strings, or an argument that they are satisfiable with
  real strings.
- `rec` functions on symbolic arguments lose Strata's unfolding; 7 Python programs Strata proves are UNKNOWN for it.
  Unfolding a bounded number of times, as Strata does, would keep them.
- Counterexamples show the exporter's Boogie names (`$lit1`, `$strata$Str.Concat`), not the Strata literals.
- An UNKNOWN names the reasons of the markers on its trace; the program-wide marker names every program-wide reason,
  not only the one the counterexample depends on.
