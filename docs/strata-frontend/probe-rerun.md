# Rerun of the study's Boogie probes on this branch

The study's probes (`strata-study/probes/`) ran on a build of `ultimate-fork/ultimate` at `c47cc6e229`. This branch
starts from a newer `upstream/dev` (`bee4eecbde`), so step 2 of the plan reruns them on a build of this branch.

## Build used

| | |
|---|---|
| Source | branch `strata-frontend` at `b9309cc3d0` (step 1) plus the uncommitted step-2 changes (StrataCoreParser plugin). The probes do not use the new plugin |
| Build | `releaseScripts/default/makeFresh.sh -o linux -p Automizer` (2026-12-18, 386 s), product `UAutomizer-linux` |
| Solver | the bundled `z3` 4.15.4, first on the `PATH` as in `run.sh` |
| Scripts | unchanged `run.sh` and `run-variants.sh`, run on a copy of the probes folder; time limit 90 s per run, 240 s for the `FPandBP` variants |

## What ran

- `run.sh`: all 116 probes (`*.bpl`) with `settings.epf`.
- `run-variants.sh`: 14 runs with other settings (`unstructure`: 9, `allviolations`: 1, `allviolations-noassume`: 1,
  `FPandBP`: 3).
- The upstream regression test `trunk/examples/programs/regression/bpl/RequiresOldVarEquality.bpl` with that folder's
  three settings files, as `probes/README.md` describes (3 runs).

In total 133 runs, one for each file in `probes/results/`.

## Comparison

For each run, two things were compared with the recorded file in `strata-study/probes/results/`:
- the verdict (the `RESULT:` line, or the error result or timeout when there is none);
- the list of reported results with their kind and line (`CounterExampleResult [Line: 12]`, `PositiveResult …`,
  `UnsupportedSyntaxResult …`), leaving out invariants, procedure contracts and statistics.

**No verdict differs, and no list of results differs.** All 133 runs give the recorded result on this branch. The
findings of the study about Ultimate's Boogie frontend therefore still apply, including the known upstream failure of
`RequiresOldVarEquality.bpl` (UNSAFE with all three settings, the test expects Safe).
