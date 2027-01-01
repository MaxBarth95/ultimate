# Loops that write arrays: facts about each element (2027-01-01)

**Ultimate now proves rules such as "after the loop, every element is v" for arrays of any length.** Certora reports its loop limit for them, whatever `loop_iter` is.
This is step 2 of [beyond-certora-plan.md](beyond-certora-plan.md).

    ./Ultimate -tc config/AutomizerStrata.xml -s config/cvl-Reach-Automizer_Loops.epf -i <rule>.cfg.json      # needs a new build

## What was missing
The invariants for array elements (`ArrayElementCandidates`) were merged, but proposed nothing for storage arrays of our files:

| Cause | Now |
|---|---|
| The index of a write is in a temporary variable (`R34 := ...; store a R34 v`) | replaced by what the step assigns, also if the equation has to be solved for it (`i = t + 1`) |
| The index is `ite(hash + i < 2^256, hash + i, hash + i - 2^256)` | the cases are compared one by one, so the fact is about the counter: `i <= k or a[k] == v` |
| The element has a factor, as in memory (`base + 32 * i`) | the value of the counter is computed |

Candidates are only proposed. Each one is checked to be inductive before it is used, so a wrong one costs time, but not soundness.

## Results
Build: the one of the merge `d49365ada9`, with the changed class put in. 90 s per rule, busy machine.

**`loops/E.sol`, `e.spec`** (14 rules, expected answers written down before; each bug shows only from the sixth element on, or depends on the position):

| | Rules | Result |
|---|---|---|
| correct | fill, clear from the end, copy, an array in a mapping, arrays of others, fill from a start, elements before the start | 7 proved, 25-43 s |
| correct | `fillEvenOk` | **unknown**: SMTInterpol stops with "generated interpolants did not pass sanity check", with the default settings, too. Proved with the strategy CAMEL |
| with a bug | 6 | all found |

- **Certora**, `loop_iter` 7: loop limit for all 8 correct rules. On arrays of at most 7 elements (`loop_iter` 8), it confirms all 8, and finds 5 of the 6 bugs. The sixth needs a
  longer array.
- **It is due to the new invariants:** in the two rules tried without them (`setAllDone`, `setGrantsDone`), Ultimate runs out of time.
- **Not empty:** the ends of the 4 rules checked (fill, clear, copy, mapping) can be reached.

**The rules of `bench/cvl-loops`** that could be exported (27 of 30):

| 90 s each | Unchanged build, default settings | Now |
|---|---|---|
| `setAllDone`, `clearDownDone`, `setGrantsDone` | timeout | proved, 26-44 s |
| `mirrorDone` | timeout | proved, 77 s |
| `setBatch20` (bug in round 21) | timeout | found, 75 s |
| `setRoundsDone`, `setBatch100`, `sumTwiceSame`, `triangleExact` | not run with 90 s | timeout |
| `plusOneDone`, `plusOneBut20Done` | unknown | unknown, see below |

The other 16 are decided as expected.

**Earlier rules** (`k`, `l`, `m`, `r`, `t`; `loops/array-results.csv`): 94 rules, no wrong answer. `copyOk` and `nestedBad` of `k.spec`, timeouts in the earlier
notes, are decided. `shrinkOk` runs out of time, also in the unchanged build with the default settings, although it was decided in December; not looked into.

**Boogie:** the 14 programs in `regression/bpl/arrayElements` have the same answers in the old and the new build with CAMEL. With BADGER, `Nested` runs out of time in both (50 s), and the
other 13 are right in the new one. 13 unit tests pass.

## Which strategy
`BADGER`, as in the default settings. With `CAMEL`, the four correct airdrop and payout rules of `t.spec` run out of time, with and without the new invariants. `CAMEL` in turn proves
`fillEvenOk` and `shrinkOk`. `cvl-eval.py` uses the settings for loops first, and the default ones if they run out of time.

## What is open
- **Returned arrays** (`plusOneDone`): Certora's loop that copies a returned array is still unrolled ("a copy in memory"), so the answer is "unknown". Every function that returns a list is
  concerned. This is work for the exporter, and likely the most useful next step for arrays.
- **Loops in loops** where the outer one must run at least once (`setRoundsDone`).
- **Late bugs:** the new facts make the queries of k-induction larger. With CAMEL, `setBatch20` took 60 instead of 43 s.
- `assert forall` over a storage array is refused by the exporter ("a storage hash in a quantified formula"). With a free `k`, as in `e.spec`, the same can be said.
- The normal build of Ultimate was not made again; the tests used a patched copy.
