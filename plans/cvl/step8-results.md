# Step 8a: results (2026-12-30)

**Note:** until `59e86ec` of the Certora fork, a loop could lose a write to memory, so that a wrong proof was possible. Fixed, see `memory-in-loops.md`.
Until `501f506`, a condition on the state after a loop could remove rounds, with the same effect. Fixed, see `code-after-loops.md`.

Simple loops of a contract stay loops in the exported file, so Ultimate can prove rules for any number of iterations.
Writer: commit `5c26a00` of the Certora fork (branch `cfg-smt`).

## Use
    scripts/cvl2cfg.sh <contract.sol> <rules.spec> <outdir>

This is the default since Max decided so on 2026-12-30, also when Ultimate reads a `.conf`. `CVL_LOOPS=0` unrolls all loops, as Certora does.
It cannot be combined with `CVL_REACHABLE`, where the default is 0.
`<outdir>/certora/run.log` says for each function which loops were kept, and why others were not.

| Loop | Treatment |
|---|---|
| no call, no summary, no storage access that a hook may be about | kept |
| fixed, small number of iterations | unrolled, which is exact |
| any other, and all loops inside it | unrolled as before: "unknown" beyond `loop_iter` |

## How, and what differs from the plan
The plan was to never cut a loop and to reject rules with other loops. Instead:
- **Where Certora unrolls, a loop is replaced by one round that starts with arbitrary values** (class `CfgLoops`). The passes after it need a graph
  without cycles, and what they find out about such a round holds for every round. `CfgSmtWriter` closes the loop again.
- **The three risks of a cut are checked on the closed program:** a round may leave only declared variables to the next one, and there is no call or summary in it;
  otherwise the rule is refused by name. If the end of a round got lost, the values stay arbitrary and marked, so the answer is "unknown" at worst.
- **Loops that cannot be kept are unrolled**, so their rules are not lost.

## Tests
The names of the rules in `plans/cvl/loops` end in the expected verdict, written down before running.

| Set | Rules | As expected | Timeout | Unknown |
|---|---|---|---|---|
| `L.sol`, `l.spec`: counters, `break`, `continue`, nested, storage, revert, internal function called twice | 23 | 18 | 5 | 0 |
| `M.sol`, `m.spec`: other steps, arrays, storage arrays, memory, wrap-around, early return | 22 | 21 | 0 | 1 |

- **No wrong verdict.** All 5 timeouts are correct rules: `nestedOk`, `skipOk`, `storeOk`, `twiceOk` (150 s each) and `storeTwiceOk` (45 s).
  The unknown is `fillBad`, see limits.
- **Exported loops unrolled k times** (`loops/unroll.py`) against Certora's own unrolling, 54 comparisons with k = 3, 4 or 8: a violation is found by both or by neither.
- **Certora itself** (`loop_iter` 8 and 4) reports most correct rules as violated, because the loop may run longer than it unrolls.
- **Ends of the rules:** reachable for 43 of 45; unknown for `fillBad` and `findOk`.
- **Not kept, as intended:** loops with calls, hooks and summaries (`N.sol`), among them a summary with an unset local variable.
- `satisfy`, invariants, rules over any method and `.conf` input work with loops. 23 unit tests pass.
- **Without loops:** 6 earlier tasks give the same files as before, and 3 of them also with the option.

## Two errors found on the way, also without the option
- **False alarm since step 7:** beyond a limit, such as too many iterations, the exported program went on, so a later assertion could fail on an impossible run (`twiceOk`
  with `loop_iter` 3). Fixed. The 22 earlier tasks with such a limit were exported again: the 13 tasks named in step 7 still are the ones that are no longer
  "incorrect" (12 unknown, `lottery-any-user-can-picker` timeout after 90 s).
- **Wrong proof since step 1:** Certora silently assumes that arrays of structs or strings in a spec have at most `loop_iter` elements, so
  `assert xs.length != 5` was "correct". Now "unknown" with this reason. Certora itself reports `SUCCESS` for them (`loops/arrays.spec`, `rStructs` and `rStrs`).
  No spec of the earlier evaluations or of `CVLByExample` has such an array.

## Limits
- **Invariants:** Ultimate does not find relations such as "total = old total + i" by itself. See `strategy-results.md`: another strategy
  finds most of them. The table above is with the strategy WOLF.
- **Memory that was filled by a block copy** is arbitrary at the start of a round, and marked.
- **8b** (loops with calls, hooks and summaries) is not done.
