# Step 6: results (2026-12-30)

Invariants are now checked from the deployed contract, for any number of calls, with `receive` and `fallback`. Design: [step6-design.md](step6-design.md).

    CVL_REACHABLE=3 scripts/cvl2cfg.sh <contract.sol> <rules.spec> <outdir>
    scripts/cvl-reach.py <outdir>

Rules in the spec are left out (the script says so); with `CVL_SOLVE=1` Certora solves the bounded programs itself.

## Test programs of our own: 24 invariants (`reachable/tests`)
Expected verdicts were written down before the runs. Limit 50 s per file.

| Files | as expected | timeout | wrong |
|---|---|---|---|
| loop | 23 | 1 | 0 |
| bounded, 2 calls | 24 | 0 | 0 |
| loop file unrolled 3 rounds, with the same variables in each round | 23 | 1 | 0 |

- "As expected" includes `etherout` and `manyeven`, which must not be proved and give "unknown".
- The pairs cover what may be wrongly kept or wrongly renewed: time, block, sender, arguments, transient storage, ghost, immutable, storage not mentioned in the
  invariant, ether, `preserved` blocks, `receive`.
- All 24 constructors can succeed, so no proof is empty.
- Certora agrees on the bounded programs, except for `manyeven`: it reports that the loop has more iterations than it unrolls.

## Benchmark: 17 invariants (`reachable/verdicts.csv`)
| Answer | Invariants | |
|---|---|---|
| correct | 4 | for any number of calls; reasons by hand in `reachable/expected.csv` |
| incorrect | 5 | all five are real; Certora finds a violation in the same bounded programs |
| unknown | 7 | 2 because of a marked call, 5 timeouts (45 s) |
| refused | 1 | environment as parameter |

- Where Ultimate decides, Certora's result for the bounded program agrees, and so does the expected verdict.
- `cbal-ge-bal` (total >= each balance): Certora's usual check calls it incorrect for every version. Now v3, which has a bug, is incorrect, and v1 and v6 are
  **unknown**, not proved: the proof needs the sum of all balances. The same holds for three invariants of `zerotoken_bet`, which need the sum of three amounts.

## Errors that the tests found, all fixed
- **Could have given wrong proofs:** Certora's bounded checker leaves out functions that only send ether, and my filter of relevant calls ignored ether that is sent.
- **False alarms:** the value of an immutable was lost after the constructor; Certora's limit for the length of a hashed string counted as a violation (`htlc`).
- Two invariants with the same parameter name stopped the run.

## Checks that nothing else changed
- Exports without the new option: 50 files of 8 tasks are byte-identical to exports made before.
- 202 unit tests pass: those of the writer (2 new, for the loop) and Certora's own for the passes that were touched. Certora's full test suite was not run.

## Limits
- Proofs assume no reentrancy, as before, unless `CVL_REENTRANCY=1`; the two were not tried together.
- Only small contracts; one contract at a time.
- Limits of Certora's model are marked only in this mode. In the usual mode a loop with too many iterations or a long hashed string is still "incorrect", as in Certora.
