# Task B: over-approximate instead of reject, with a flag (Strata frontend)

Branch `strata-overapprox`, from `188318020d` (head of `strata-lambdas`). Worktree
`/home/max/Documents/GIT/ultimate-fork/ultimate-strata-overapprox`. Four other sessions (A: reachability pruning and
the datatype-quantifier rewrite, C: axioms after a procedure, D: two Ultimate crashes, E: loop invariants) change the
same plugin in parallel, so the feature goes into new classes with small hooks in `StrataSupportChecker` and
`StrataCoreSource`.

## Why

Strata-Python writes every value as the datatype `Any` and every operator as a function over it (`python.md`). Even
with the prelude pruned, each of the 49 Python programs is rejected for strings (49), datatype quantifiers in axioms
(49, the dictionary axioms) and, in 47 of them, `rec` functions applied to non-ground arguments (and axioms after a
procedure, task C). These constructs sit mostly in branches the program never takes: `x + y` on two integers goes
through `PAdd`'s int case only, but `PAdd`'s body also has the string case (`Str.Concat`) and the list case (the `rec`
function `List_extend`).

## Idea

Do not reject these three constructs. Translate them to something that has *more* behaviours than Strata's meaning
(an over-approximation), so that SAFE stays sound, and flag every place where the over-approximation could matter, so
that a counterexample that could depend on it is reported as UNKNOWN, never as UNSAFE.

Everything else the plugin rejects stays rejected.

## Ultimate's mechanism, and its limits

- A Boogie function with the attribute `{:overapproximation "r"}`: `Expression2Term` translates each application to a
  fresh auxiliary variable and records `r` with the application's location. `TransFormulaAdder` puts an `Overapprox`
  annotation on the code block. `CegarLoopResultReporter` turns a counterexample with such an edge into an
  `UnprovableResult` ("Reason: overapproximation of r at line n"), overall UNKNOWN
  (`regression/bpl/toolDirectives/Overapproximation.bpl`; checked on a 0-ary function, `probe/flag.bpl`).
- Limits, which rule out putting the attribute on the over-approximated functions themselves:
  - the fresh variable is not a function: two applications to the same arguments get different values, and the values
    of ground `rec` applications that the exporter computes would be lost;
  - under a quantifier, the fresh variable does not depend on the bound variables: `assume forall x :: f(x) == x`
    becomes `exists a :: forall x :: a == x`, which is *stronger*, an under-approximation (unsound);
  - in an axiom it leaves a free variable (`Boogie2SMT.declareAxioms` asserts there is none).
  - An axiom, and a dropped axiom, are on no trace: a counterexample can depend on them without passing a flagged
    edge.

## Design

### The marker

The over-approximated symbols keep their meaning as uninterpreted functions (functional, consistent with the ground
values). The flag is a separate, semantically empty statement:

```
function {:overapproximation "<reason>"} $oa$K() returns (bool);   // one per reason
...
assume $oa$K();     // inserted right before a statement that uses an over-approximated symbol
```

`assume $oa$K()` becomes `exists a :: a`, i.e. `true`, so the program's meaning does not change, but every trace
through it is flagged. The plugin marks these statements as generated, so the backtranslation hides them; the
reason is in the UNKNOWN result.

### Which statements are flagged

*Tainting occurrences:*
- an application of a string operation (`{:strata_op}` of the string theory);
- an application of a `rec` function to non-ground arguments (the plugin's existing notion of ground);
- an application of a function with a body whose body has a tainting occurrence (transitively; Ultimate inlines every
  body).

A statement with a tainting occurrence in its expressions (assert, assume, assignment, call arguments, `if`/`while`
condition) gets a marker right before it, in the same block, so that every path to the statement passes the marker.
- `while`: the marker goes before the loop if the condition or an invariant is tainted (every path into the loop
  passes it).
- A tainted `requires`/`ensures` of procedure `P`: a marker at the start of `P`'s body (paths that assume the
  `requires` or check the `ensures` start there) and before every call of `P` (paths that check the `requires` or
  assume the `ensures` pass the call).

### Program-wide flag

Where no statement can carry the flag, every counterexample is flagged: a marker at the start of every procedure body
(every trace starts at the entry of a procedure with a body: library mode). Reasons:
- an axiom (including a lambda definition and the exporter's constant and datatype-fact axioms) with a tainting
  occurrence;
- an axiom with a datatype quantifier that the witness rule rejects (`LIMITATIONS.md` §4.4), dropped or kept (below);
- a quantifier anywhere whose bound variable's type mentions `string` (directly, or in a map or type argument): the
  uninterpreted sort may be finite in a model, Strata's strings are not (below).

### The three over-approximations

1. **Strings.** `string` stays the exporter's uninterpreted type; each string operation an uninterpreted function
   (tainting). Literals (`{:strata_string}` constants) stay constants. Literals with the same value are made equal,
   literals with different values distinct, through one injective code function:
   `function $oa$strcode(string) returns (int); axiom $oa$strcode(lit_i) == i;` (n axioms, not n² disequalities).
   Both facts hold for Strata's strings, so adding them keeps an over-approximation; they make string equality exact
   on literals (`"a" == "b"` is not a possible path).
   Regular expressions, sequences, sets: still rejected.
2. **`rec` functions applied to non-ground arguments.** Keep the uninterpreted function (the defining axiom stays
   dropped, the ground values stay). The real function is one interpretation of it, so this is an
   over-approximation; applications are tainting.
3. **Datatype quantifiers in axioms** (the witness rule's rejection in an axiom). Preference
   `Datatype quantifiers in axioms`:
   - `DROP`: remove the axiom. Fewer assumptions, more behaviours. No quantifier over datatypes reaches the solver,
     which avoids the model-finding timeouts of `LIMITATIONS.md` §5.2.
   - `KEEP`: keep it. The axiom holds in every model of Strata's program, and the real datatypes satisfy the
     exporter's facts, so every real execution is still an execution of the abstraction.
   Either way a program-wide reason. The default is chosen by measurement (both are measured).

The preference `Over-approximate unsupported constructs` (default on) switches all of this off, which gives the
rejection of before.

### Soundness argument

*SAFE.* Each change keeps every real execution: an uninterpreted function admits the real one as an interpretation;
the literal facts and kept axioms are true of Strata's strings and of every model of the program's axioms; a dropped
axiom removes an assumption; a marker is `assume true`. So the set of abstract executions contains the real ones,
and a SAFE proof covers them.

*UNSAFE.* A counterexample is reported as UNSAFE only if no edge on it is flagged. Then:
- no program-wide reason exists, so every axiom is exact (it has no tainting occurrence, none was dropped or is a
  flagged kept one), and no quantifier ranges over a type that mentions `string`;
- no statement on the trace has a tainting occurrence: the trace formula does not mention string operations,
  symbolic `rec` applications, or bodies that contain them. (Ground `rec` applications have the exporter's computed
  values, as before.)
The satisfying assignment interprets `string` as some sort in which the literals are distinct. The formula uses
strings only through equality, literals, uninterpreted functions of the program, datatype constructors and maps, and
quantifies over no string-mentioning type. Such a model can be extended to one with infinitely many strings (the
theories involved, EUF, arrays, arithmetic, are stably infinite), and mapped onto Strata's strings with each literal
to its value. The string operations and the over-approximated `rec` functions do not occur, so they can be
interpreted as Strata's. So the counterexample is a real execution, as far as the existing frontend's argument goes
(datatype facts and the witness rule, `LIMITATIONS.md` §4.3-4.4).

Things that are *not* argued but excluded: quantifiers over strings (program-wide), string operations or symbolic
`rec` applications under program-wide reasons (counterexamples are UNKNOWN anyway).

### Not chosen

- `{:overapproximation}` on the over-approximated functions themselves (limits above).
- Confirming a flagged counterexample with Strata (`strata verify`): its verdicts are modular (calls by contract,
  loops cut at invariants), so a failed Strata check is not a real execution either. Left as future work.
- Ground evaluation of string operations on literals (as for `rec`): not needed for the measured programs.

## Steps

1. This plan; commit.
2. `StrataOverapproximation` (collector) and hooks in `StrataSupportChecker`: the three rejections become records when
   over-approximation is on. Preferences. Commit.
3. `StrataOverapproximator`: literals, axiom drop/keep, taint analysis, markers, program-wide flag; hook in
   `StrataCoreSource` (after the checker, and after `StrataLambdaEncoder`), generated markers hidden. Commit.
4. Regression tests (`trunk/examples/programs/regression/strata/overapprox_*`), each change with a safe and an unsafe
   case; existing `unsupported_strings`, `unsupported_rec_symbolic*`, `unsupported_datatype_forall_axiom` change
   expectation. Run the whole folder before and after on the tool copy; compare. Commit.
5. Measurement on the pruned and unpruned Core files: Python (49, the 8 handwritten ones in particular), Laurel (18),
   Solidity (56); both axiom modes; before/after table; every verdict compared with Strata's. Also, measurement only,
   with the axiom scope rule (task C) switched off in a scratch build, to show what B and C give together.
6. Docs: `docs/strata-frontend/OVERAPPROX.md` (design, soundness, results), a short note in `LIMITATIONS.md`. Commit.
