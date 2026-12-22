# Plan: use loop invariants of Strata programs (task E, branch strata-loop-invariants)

Base: 188318020d (strata-lambdas). Five sessions work in parallel on the Strata support (A-E); this one touches
StrataCoreParser only through a new class, a preference and a hook of a few lines in `StrataCoreSource`.

## Problem

Four small loops with user-written invariants time out in Ultimate (60 s and 300 s), although Strata / jverify prove
them: Java `LoopSafe`, `GaussianSum` (jverify), Solidity `loop_safe`, `control_flow` (pruned prelude).

## Findings (before implementing)

1. Translation. The exporter writes Strata's `while (g) invariant I { B }` as the Boogie
   `while (g) invariant I; { B }` (`Export.lean`, `.loop`), with the facts of the head before the loop and at the end
   of the body, and a `decreases` measure as asserts in the body. Ultimate's `UnstructureCode` turns each
   non-free invariant into an `assert` at the loop head (free ones into `assume`), and the ICFG builder gives it an
   error location of type `LOOP_INVARIANT_VIOLATION`. So Ultimate checks the invariant at every visit of the head and
   assumes it after the check, but does not use it otherwise: no setting of TraceAbstraction, the ICFG builder or the
   Boogie preprocessor uses loop invariants as predicates or cut points (`InvariantChecker` is dead code).
2. Why no proof. With `AutomizerBpl.epf` (strategy FIXED_PREFERENCES, forward predicates with z3) the interpolants are
   the exact states of each unrolling (`i == 1 && s == 2`, ...), never `i <= n`; the CEGAR loop unrolls (trace
   histogram 13-62) until the timeout. With `Trace refinement strategy=CAMEL` (Craig interpolation with SMTInterpol
   first), `LoopSafe`, `loop_safe` and `control_flow` are SAFE in 6-29 s; `FPandBP` still times out on `LoopSafe`. `GaussianSum`
   needs the nonlinear invariant `s == i*(i+1)/2`, which no interpolation finds: it times out with every setting.
   So three of the four are a setting problem, the fourth needs the invariants.

## Decision

Cut loops at their invariants, as Boogie and `strata verify` do, as an option of the Strata parser
(preference "Cut loops at their invariants", default off, settings file `loopcut/AutomizerBpl-CutLoops.epf`).
A new class `StrataLoopCutter` rewrites each `while` with at least one checked invariant:

```
assert I;                       // on entry (each checked invariant, in order)
havoc M;                        // annotated Overapprox("loop cut at its invariants")
assume I;                       // every invariant, checked and free
while (g) { B'; assert I; assume false; }   // one iteration from an arbitrary state satisfying I
```

`M` are the variables the body may modify: targets of assignments (root of array/struct targets), `havoc`, call
results, the `modifies` clauses of called procedures (Ultimate's type checker enforces them, transitively), all
recursively through nested statements and inner (already cut) loops. The new loop keeps `break` and `goto` out of the
loop meaningful.

Why it is sound:
- SAFE: if all assertions of the cut program hold, every invariant holds on entry and is preserved by one iteration
  from any state satisfying it, i.e., it is inductive, so it holds at every visit of the loop head of the original
  program, and the cut program's traces through the havoc simulate the original program's traces (standard Boogie
  loop cut). Everything checked in the original program is checked in the cut program (the body's assertions, the
  invariants, everything after the loop).
- UNSAFE: a counterexample that passes a havoc of a cut may not exist in the original program (invariant too weak).
  The havoc carries an `Overapprox` annotation, so TraceAbstraction reports such a counterexample as unknown
  (`UnprovableResult`, "overapproximation of loop cut at its invariants"), like the overapproximated functions of
  `regression/bpl/toolDirectives/Overapproximation.bpl`. A counterexample that passes no havoc is a trace of the original
  program: the code before every cut loop is unchanged, and the entry `assert I` is the check of the first visit of
  the loop head.
- Rejected with an exception (never silently degraded): a `goto` from outside a cut loop into its body (it would
  enter the body without the havoc), a callee whose modified global is shadowed by a local of the caller, and
  statements Strata never produces (fork, join, atomic).

Cost: with the option on, a real violation after or inside a loop with invariants becomes UNKNOWN (as in Strata,
which also cuts the loop). Hence default off; the measurements show what each mode gives.

Alternative considered: invariants as hints (seed predicates of the abstraction). It keeps Ultimate's verdicts, but
needs a new refinement module in TraceAbstraction, and for `GaussianSum` the invariant alone is not enough (the range
check also needs `n <= 65535`, which is not part of the invariant and would have to come from interpolation of the
precondition). Not done; noted as future work.

## Steps

1. Baseline: whole strata regression folder with `AutomizerBpl.epf` on the tool copy (before).
2. `StrataLoopCutter` + preference + hook after the location relocation (so copies carry Strata locations and the
   Strata messages of the invariants' checks). Messages say whether the entry or the preservation check failed.
3. Regression tests in `regression/strata/loopcut/` with `AutomizerBpl-CutLoops.epf`: safe and unsafe cases
   (nonlinear invariant proved; invariant fails on entry: UNSAFE; too weak / non-inductive invariant: UNKNOWN; a
   global modified by a callee in the loop, a variable modified before a `goto` out of the loop: not SAFE).
   `.testignore` for the verdicts the files have without the cut.
4. Measure: the four programs, every Java/Solidity/Python/Laurel Core file with `while`, the regression folder, with
   and without the cut; compare every verdict with Strata's.
5. Docs: `docs/strata-frontend/LOOP-INVARIANTS.md`, a short note in `LIMITATIONS.md`.

## Changes during implementation

- The cut havocs only if the guard holds on entry (`if (g) { havoc M; assume I; while ... }`), as Strata's loop
  elimination does. Without it, Solidity `control_flow` was UNKNOWN (its postcondition needs the zero-iteration path
  with the state unchanged), and the real violations of `LoopUnsafe` and Solidity `loop_unsafe` (zero iterations)
  became UNKNOWN. Regressions `cut_not_entered_safe`, `cut_not_entered_wrong`.
- Free invariants are assumed on entry as well (Ultimate assumes them at every visit of the loop head).
- `AutomizerBpl-CutLoops.epf` = `AutomizerBpl-Strata.epf` + the option: with "Stop after first violation", a first
  counterexample through a cut (reported as unknown) left the other checks unanalysed, so a real violation could be
  lost (regression `cut_real_violation_first`).
- The generated assertions and assumptions get an empty attribute array (the backtranslation dereferences it).
- `StrataRegressionTestSuite` accepts `//#Unknown` (new `StrataUnknownDecider`: an `UnprovableResult`, no
  counterexample, no timeout, no error), since a sound cut must answer unknown on some programs.
