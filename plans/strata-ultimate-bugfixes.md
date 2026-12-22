# Task H: the remaining Ultimate bugs found with the Strata front ends

Branch `strata-ultimate-bugfixes`, from `strata-frontends-merged` (346cd6997e). Fix each bug at its cause; no
UNKNOWN instead of a crash, no swallowed exception, no excluded test, no raised limit. One commit (or a small series)
per bug, touching only the plugin the bug lives in. Commits in general Ultimate code must not depend on the Strata
plugin, so that they can be cherry-picked onto upstream `dev`; each gets a plain Boogie reproducer where possible.

Tool: a copy of the merged Automizer (`scratchpad/taskH/UA`), patched class by class; `UA-orig` stays unpatched for
before/after comparisons.

## Bugs, root causes, fixes

1. **Timeout reported as ERROR** (`Not enough levels on assertion stack`), Solidity b3_token, b5_escrow, b6_erc20,
   sum_token.
   - Root cause: `Scriptor.pop` lowered `NoopScript`'s stack level *before* it sent `(pop n)` to z3. After the
     toolchain timeout killed z3, the send threw `ToolchainCanceledException`; the wrappers above the `Scriptor`
     (`UndoableWrapperScript` of `SmtUtils.simplify`) had not counted that pop, so their `restore` in the catch path
     popped again, `NoopScript.pop` found too few levels and threw `SMTLIBException`, which replaced the
     `ToolchainCanceledException`. Seen in `HoareAnnotationComposer` → `SmtUtils.simplify` after all locations
     were proved.
   - Fix (`SMTSolverBridge`, `Scriptor`): count a push or pop only after the solver confirmed it; a pop of more
     levels than there are throws before anything is sent. Test `ScriptorDeadSolverTest`.
2. **`NNF required for sound overapproximation`** in `QuantifierOverapproximator`, Python test_bool_or,
   test_truthiness_float.
   - Root cause: the caller passes NNF (`SimplifyDDA2` converts its input), but NNF only constrains the Boolean
     structure *above* the atoms. `convert` descended into the arguments of atoms, e.g.
     `(Any..isexception (from_bool (not (and ...))))`, and threw on the Boolean argument of a constructor; and it
     replaced a quantified formula inside an atom by true/false, which is not an over-approximation there (the
     polarity of an argument position is unknown).
   - Fix (`Library-SmtLibUtils`): `convert` descends only through `and`/`or`; a literal (atom or negated atom) that
     contains a quantifier to be replaced is replaced as a whole by the over-approximating constant; a non-literal
     below the NNF structure still throws. Test `QuantifierOverapproximatorTest`.
3. **SMTInterpol's interpolant check throws** on `regression/bpl/QuantifiedAssignment01.bpl` with
   `-nestedInterpolants` and `PdrAutomizerBpl` (excluded in `regression/bpl/.testignore`).
   - Root cause: the checker, not the interpolant. SMTInterpol's clausifier introduces `@AUX` functions for
     Boolean subformulas under a quantifier (here `@AUX0(v) := (and (= (g v) 0) r)`), and the input clause of a
     proof leaf contains them. The checking solver (interpolant-check-mode) has neither the defining clauses nor
     does its term compiler expand `@AUX` applications, so `@AUX0` was uninterpreted for it; the clause did not
     follow from the A part and `checkInductivity` threw `AssertionError` for a correct partial interpolant (the
     final interpolant `(or (not r) (= 0 (g 7)))` is correct).
   - Fix (`SMTInterpol`, `InterpolantChecker`): expand `@AUX` applications by their definitions before asserting
     in the checking solver. Tests `QuantifiedAssumeAuxFunction.bpl` (safe) and `...Wrong.bpl` (unsafe); the two
     `.testignore` entries are removed.
4. **"Stop after first violation" stops at an over-approximated counterexample**, so a real violation at another
   error location is never found (worked around in `loopcut/AutomizerBpl-CutLoops.epf`).
   - Root cause: `AbstractCegarLoop.iterate` returned after any feasible counterexample when stop-after-first-
     violation is on, and `processFeasibilityCheckResult` marked all remaining locations UNKNOWN;
     `TraceAbstractionStarter` stopped after the partition on any UNSAFE, including those carrying
     `UnprovabilityReason`s (over-approximation), which are reported as unknown.
   - Fix (`TraceAbstraction`): a counterexample with unprovability reasons does not stop the loop: it is excluded
     from the abstraction as when stop-after-first-violation is off, the other locations stay open, and the starter
     stops only on a real violation. Test `toolDirectives/OverapproximationThenViolation.bpl`; loop cut:
     `cut_real_violation_later.core.st`, workaround removed from `AutomizerBpl-CutLoops.epf`.
5. **`StrataBacktranslator.Renamer` throws a NullPointerException** on an `AssertStatement` without attributes.
   - Root cause: `Renamer` read `getAttributes().length` without a null check; Boogie ASTs allow null attributes.
   - Fix (`StrataCoreParser`): check for null; the loop cutter creates its statements without attributes again.
     Test `loopcut/cut_entry_wrong_names.core.st`.
6. **Investigate: Solidity b2_counter makes z3 run out of its 1 GB.**
   - Finding: not an encoding blow-up. The query (iteration 3, `IncrementalHoareTripleChecker` during the
     difference) is small: 8 assertions, 2.7 KB. Its postcondition is a forward predicate
     `exists heap$in : Heap, w : int :: ...` that quantifier elimination cannot remove, because Ultimate has no
     datatypes: `MkHeap`, `Heap..data`, `Heap..nextReference` are uninterpreted (LIMITATIONS §4.3), and without
     surjectivity of the constructor `exists h :: F(data(h), next(h))` is not `exists a, n :: F(a, n)`. Negated, it
     is a `forall` over an uninterpreted sort with nested arrays, on which z3's model-based instantiation grows to
     about 900 MB within its 12 s timeout (replayed standalone: the query before it gives `unknown` at 12 s, this one
     reaches the limit). A real fix needs SMT-LIB datatypes in `Boogie2SMT` (then the elimination is exact), not a
     change of this task.

## Tests

- A reproducer per bug that fails before and passes after (plain `.bpl` for general Ultimate code, Core for the
  Strata plugin).
- Regression before and after: `regression/strata` (182 files, `AutomizerBpl.epf`), `regression/strata/loopcut`
  (`AutomizerBpl-CutLoops.epf`), `regression/bpl` with `-nestedInterpolants` and `-forwardPredicates` (and
  `PdrAutomizerBpl` for bug 3). Every TIMEOUT and ERROR rerun once; at most 2 Automizer instances at a time.
- Every verdict difference explained; no new wrong SAFE or UNSAFE.

## Docs

- `docs/strata-frontend/frontend-branches-report.md`: status column of the bug table.
- `docs/strata-frontend/LIMITATIONS.md` where it mentions these bugs.
