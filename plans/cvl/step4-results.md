# Step 4: results (2026-12-30)

External calls and ether balances; 198 tasks from 13 further contracts of the benchmark.
Writer: commit `c5c6898` of the Certora fork (branch `cfg-smt`).

## Evaluation (Certora's default model of unknown calls)
| Expected | Certora | Ultimate | Tasks |
|---|---|---|---|
| correct | correct | correct | 64 |
| correct | correct | timeout | 1 |
| correct | incorrect | incorrect | 10 |
| incorrect | incorrect | incorrect | 57 |
| incorrect | incorrect | unknown, incorrect without marks | 56 |
| incorrect | incorrect | timeout | 3 |
| incorrect | correct | correct | 1 |
| incorrect | no verdict | not exported | 6 |

Since 2026-12-31 (`rerun-results.md`): the 10 in the first of these "incorrect" rows are "unknown", and 2 of the 57 are "unknown, incorrect without marks".

- **No contradiction** in any task or any of the 453 rules: Ultimate never proves what Certora refutes, nor the other way round.
- 209 of the 453 rules say nothing about Ultimate: Certora's simplifier had already proved them.
- Per task: `calls/results.csv`. Expected verdicts: `calls/expected.csv`, written before any run of step 4 and not changed since.

**Differences**
- **56 unknown:** the counterexample goes through a value that an unknown call may change, which is marked as `abstraction`. Without the marks, Ultimate
  answers "incorrect" like Certora in all 56.
- **Timeouts (4 tasks, 8 files):** `payment_splitter` P4 and P5, `tinyamm` P3, `vesting_wallet` rel-le-bal (v1; one rule of v2). They stay with
  300 s and two at a time. The files looked at (7 of 8) multiply or divide two unknown words, and Ultimate stops in its second iteration.
- **6 not exported:** `deposit_eth` v3 calls `address(0)`; Certora itself stops ("resolved to a fallback function. This is unsupported").
- **11 wrong expectations,** both tools agree against them:
  - 10 of `htlc` `reveal`: Certora hashes strings only up to 224 bytes and asserts that they are not longer. `--optimistic_hashing` would only assume it,
    so it is not used. In `reveal-auth-owner` v6 the verdict is as expected, but the counterexample is this assertion, too.
  - `lottery` any-user-can-enter: the exported code of `push` has no check of the length, and an assumption keeps the length away from 2^256.

## What Certora assumes about a call to an unknown contract
| | Default | `CVL_REENTRANCY=1` |
|---|---|---|
| storage of the caller | unchanged: **no reentrancy** | arbitrary |
| storage of other contracts, ghosts, return data | arbitrary | arbitrary |
| ether balances | arbitrary, but the caller's does not decrease and the callee's stays (**unsound** by Certora's own text) | the callee's is arbitrary, too |
| result | may succeed or fail | same |

A static call only returns arbitrary data; `delegatecall` makes the caller's storage arbitrary. **Verdicts of both tools inherit this.**

### How much depends on it
Of the 59 tasks in contracts with calls that Certora proves by default, 52 were repeated with `CVL_REENTRANCY=1` (`calls/reentrancy-certora.csv`):
**24 proofs are lost, 28 hold.** The run was stopped for time, so 7 tasks are missing, and these are **Certora's verdicts only**. Ultimate was run
on two of the tasks (`bank-withdraw-*`) and agrees, one of them only without marks.
- 7 of the 24 are labelled incorrect in the benchmark: the default misses a real violation (`bank`, `call-wrapper` v3 and v4).
- 17 are labelled correct, so the mode may be too coarse there. Certain for `call-wrapper` v2 and v5: a
  `nonReentrant` lock protects them, and the mode ignores it. The others were not looked at one by one.

## Changes
- Writer: havoc for unknown calls (storage, balances, ghosts) carries an `abstraction` mark, except in Certora's own checks for reachability.
- `scripts/certora-tools/tac_optimizer`: stand-in for a Rust tool of Certora that contracts with loops need. It answers "undecided", so Certora asks Z3.
  This corrects step 0, which said that no Rust tool is needed.
- `cvl-eval.py`: several contracts, helper functions and libraries of the benchmark, outdated hook syntax, second run without marks.

## Tests
15 unit tests pass. The 42 small programs give the wanted verdict; all 17 `.tac` files are decided.

## Left out
`template` (needs `satisfy`, step 5), `crowdfund` owner-only-recv (a hook without a rule), `social_recovery_wallet` (no specs).
