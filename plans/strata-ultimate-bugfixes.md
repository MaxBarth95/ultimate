# Task H: the remaining Ultimate bugs found with the Strata front ends

Branch `strata-ultimate-bugfixes`, from `strata-frontends-merged` (346cd6997e). Fix each bug at its cause; no
UNKNOWN instead of a crash, no swallowed exception, no excluded test, no raised limit. One commit (or a small series)
per bug, touching only the plugin the bug lives in. Commits in general Ultimate code must not depend on the Strata
plugin, so that they can be cherry-picked onto upstream `dev`; each gets a plain Boogie reproducer where possible.

Tool: a copy of the merged Automizer (`scratchpad/taskH/UA`), patched class by class; `UA-orig` stays unpatched for
before/after comparisons.

## Bugs, root causes, fixes

Filled in as each bug is done.

1. **Timeout reported as ERROR** (`Not enough levels on assertion stack`), Solidity b3_token, b5_escrow, b6_erc20,
   sum_token.
   - Root cause: (see below)
   - Fix:
2. **`NNF required for sound overapproximation`** in `QuantifierOverapproximator`, Python test_bool_or,
   test_truthiness_float.
   - Root cause:
   - Fix:
3. **SMTInterpol's interpolant check throws** on `regression/bpl/QuantifiedAssignment01.bpl` with
   `-nestedInterpolants` and `PdrAutomizerBpl` (excluded in `regression/bpl/.testignore`).
   - Root cause:
   - Fix:
4. **"Stop after first violation" stops at an over-approximated counterexample**, so a real violation at another
   error location is never found (worked around in `loopcut/AutomizerBpl-CutLoops.epf`).
   - Root cause:
   - Fix:
5. **`StrataBacktranslator.Renamer` throws a NullPointerException** on an `AssertStatement` without attributes.
   - Root cause:
   - Fix:
6. **Investigate: Solidity b2_counter makes z3 run out of its 1 GB.**
   - Finding:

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
