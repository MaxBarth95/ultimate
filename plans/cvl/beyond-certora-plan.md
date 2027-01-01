# Proving more than Certora: build on loops


**State, 2027-01-01:** steps 1 and 2 are done, see [array-elements-results.md](array-elements-results.md). Step 4 was done in the meantime (`5736f0b` of the fork). Step 3 is next, starting
with its design. Instead of a large benchmark of our own, the 30 rules of `bench/cvl-loops` in Strata-Solidity-fork were used, plus `loops/e.spec`.

## Context
Certora unrolls loops (`loop_iter`). Beyond the limit it reports a violation, or assumes the limit is enough (`optimistic_loop`). Ultimate finds invariants, so its proofs hold for any number of iterations.
We have shown this for 4 airdrop and payout rules, 8 checks of `BankAccounts` and 3 rules of `DoublyLinkedList`.

The question is how to widen this lead. Two kinds of loops matter:

| Loop | Certora | We today |
|---|---|---|
| In the contract (`for`, `while`) | bounded | kept; counters, sums and comparisons work. **Facts about each array element are the gap** |
| The sequence of transactions | one call at a time, so the user must supply an inductive invariant | `CVL_REACHABLE`: any number of calls. **But contract loops are then unrolled** |

**Recommendation:** first element-wise array invariants, then both kinds of loops together. Nobody has to write an invariant in either case, and bounded unrolling cannot do either.

### Evidence for the gap
- `copyOk` (`loops/k.spec`) times out, and so do `nextPrevMatch` and `inList` for `insertSorted` of `DoublyLinkedList`. `SortedArray` is undecided.
- Our tests hide the gap: `findOk` only covers the empty array, and hardly any rule says "after the loop, every element ...".
- The generator for such invariants is merged (`ArrayElementCandidates`, commit `aafe399719`), but off by default and **never tried on CVL**.
- The benchmark repositories have few loops (43 in 297 contracts), and none calls another contract. They cannot show the advantage; we need our own set.

## What counts as "more than Certora"
A rule counts only if all of these hold:
1. Certora reports only its loop limit as violation, and needs `optimistic_loop` to accept the rule.
2. Ultimate proves it, and the end of the rule can be reached (`-rule_not_vacuous`).
3. A twin with a bug in a late round (5 or later) is not proved, and preferably refuted.
4. With at most 3 rounds, Ultimate and Certora agree (`loops/unroll.py`).

Points 3 and 4 matter because kept loops have already given us three wrong proofs.

## Steps
One commit per step, no push. First copy this plan to `plans/cvl/beyond-certora-plan.md`.

### 1. Loop benchmark and baseline
- New `plans/cvl/loops/E.sol`, `e.spec`, about 12 pairs (`...Ok`, `...Bad`), expected verdicts written down before running:
  - fill, copy, clear and reverse-order fill of a storage array; batch write to a mapping
  - maximum is at least each element; `find` returns false only if no element matches
  - remove by shifting; an untouched element stays the same; two loops in a row
- Patterns from real contracts, written by us: batch transfer, vesting payouts, whitelist update, binary search over checkpoints.
- Run these and the existing loop rules with today's build. The published numbers are from before the merge `d49365ada9`.
- Result: a table of rules by cause (element-wise, sum, nonlinear, memory, solver error). **It decides whether the order of steps 2 to 5 stays.**

### 2. Element-wise invariants on CVL files
- New settings file `cvl-Reach-Automizer_Loops.epf`, based on the default one: parallel CEGAR loop, one k-induction worker, "Propose invariants for array elements written in loops" on, and `External_ModelsAndUnsatCoreMode`, which the invariant supplier needs.
- Compare with BADGER alone on the set of step 1.
- Likely obstacles, to fix only if seen:

| Obstacle | Fix |
|---|---|
| `assert forall i. P(i)`: the index is bound, so no candidate is found | In `CfgSmtWriter`, replace an asserted outer `forall` by an arbitrary constant. This is exact. Check first whether Certora already does it |
| The index is hidden behind helper functions or a wrap-around `ite` | Expand them in `ArrayElementCandidates`; `BelowMaximum` already removes many |
| Mappings with several keys | The generator supports one integer index only; extend it if the table shows a need |

- A candidate is only used after the inductiveness check, so a bad one costs time, not soundness.

### 3. Contract loops together with any number of calls
- Today `CfgLoops.isOn` is off when `CfgSmtReachable` is set, and `cvl2cfg.sh` refuses the combination.
- **Design first** (`plans/cvl/loops-and-reachable-design.md`). Main risk: what the inner loop hands to its next round, compared with what the outer loop over calls does. A mistake here can give wrong proofs.
- Then: nested cut in `CfgLoops`, `LoopPoint` and `CfgSmtWriter`. The existing refusals for undeclared variables stay as safety net.
- Target: an invariant such as "total paid <= total deposited" for a contract with a batch payout, from the constructor on. Certora cannot prove this without an inductive invariant *and* a loop assumption.

### 4. Arrays created with `new` before a loop
Already designed (`new-arrays-design.md`) and tried by hand: 13 of 13 unknown rules were decided in the first two sets. About 100 lines in `CfgSmtWriter`. It can move before step 3, as it is small and independent.

### 5. Use unrolling and invariants side by side
Some rules are easier unrolled (`CVL_LOOPS=0`), others only work with kept loops. `cvl-eval.py` exports both:
- "correct" from either file counts; the unrolled one only proves a rule if the limit cannot be exceeded, which is marked already
- "incorrect" from either file is real

### Not now
- Summaries and `DISPATCHER` in loops, `requireInvariant` in hooks (1 of 458 specs): little gain for what they cost.
- Products of two unknowns: hard for us as well, and no loop advantage.
- Invariants written by the user in CVL: a fallback if step 2 finds too few.
- Giving our invariants back to Certora: attractive, because Certora could then check them itself. Worth a design of its own after step 2.

## Critical files
| Where | Files |
|---|---|
| Fork `certora-prover-cfg-smt/src/main/kotlin/cfgsmt` | `CfgLoops.kt`, `LoopPoint.kt`, `CfgSmtWriter.kt` |
| Ultimate | `trunk/source/Library-KInduction/.../kinduction/ArrayElementCandidates.java`, `trunk/source/TraceAbstraction/.../parallel/invariants/InvariantSupplier.java` |
| Scripts and settings | `scripts/cvl2cfg.sh`, `scripts/cvl-eval.py`, `scripts/cvl-reach.py`, `trunk/examples/settings/default/automizer/cvl-Reach-*` |
| Reused for checks | `plans/cvl/loops/unroll.py`, `plans/cvl/reachable/tests` |

## Verification
- **Per step:** the four conditions above for every new proof; no `...Bad` rule is ever proved.
- **Nothing else changed:** exports of the earlier loop programs are identical, except where the step is meant to change them; no earlier verdict flips.
- **Unit tests:** `./gradlew test --tests 'cfgsmt.*'` in the fork, `ArrayElementCandidatesTest` in Ultimate.
- **Step 3 in addition:** the 24 invariants of `reachable/tests` keep their verdicts, and pairs where a value is wrongly carried or wrongly renewed must change the verdict.
- **Runs:** rules are independent, so run a few in parallel, each with its own `-data` directory, limited by cores and memory. 60 s per rule for a first pass, longer only for timeouts.

## Goal
After steps 1 and 2: element-wise rules such as fill, copy and "maximum of all" proved for any array length, with their buggy twins refuted. After step 3: one contract with a batch loop whose invariant holds
for any number of calls and iterations. These two would be the headline examples for the Certora report. Neither is certain; step 1 shows early how far we are.
