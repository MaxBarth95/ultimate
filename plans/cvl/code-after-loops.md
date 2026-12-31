# Kept loops: conditions after the loop (2026-12-31)

**Until `501f506` of the Certora fork, a condition after a kept loop could lead to a wrong proof (since step 8a). Fixed.**

    rule upReqBad(uint256 n) { require c() == 0; up(n); require c() == 5; assert false; }     // up(n) adds 1, n times

This is wrong for `n = 5`, but Ultimate said "correct". `upReqGeBad` and `downReqBad` (`loops/x-after.spec`) were wrongly proved, too.

- **Cause:** after the end of a round, the program still went on with the code after the loop. Certora's interval analysis also reasons backwards, so it
  took `c() == 5` for a fact about the end of *each* round, and assumed `4 <= c() <= 5` at the start of each one. It only holds for the last round.
- **Fix:** `CfgLoops.number` lets the program end where a round ends.
- **The export that failed** showed this: `snapshotOk` and `sharesOk` (`loops/u.spec`) had a fixed value (0) in place of the arbitrary value of a loop variable, which the
  writer refused. With the fix such a value holds for each round, so it is now assumed at the start of each round.

## One refused rule no longer blocks the others
`cvl2cfg.sh` writes the other rules, prints the refused ones with the reason, lists them in `settings.json` under `refused`, and still ends with exit code 4.
If Certora reports any other failure, if the reasons are incomplete, or if a file is missing, nothing is delivered, as before. The same for `--output`, which Ultimate itself uses: it
could not tell that rules are missing.

## Checks
| Test | Result |
|---|---|
| `x-after.spec`, 9 rules | 8 as expected, `upTwoBad` timeout (60 s) |
| `u.spec`, 7 rules, all exported | 3 as expected, 4 unknown |
| Earlier rules, solved again (`h`, `r`, `t`) | the same verdicts as before |
| `BankAccounts` (9) and `DoublyLinkedList` (3), the proofs beyond Certora | all still proved; `emptyAccount` of `withdraw`, a timeout before, too |

- **Earlier exports:** nearly all files differ, as the dead code after a round is gone. I compared the part that can be reached: an assumption is missing in the new files of
  `countOk`, `readsOk`, `downOk`, `aroundOk`, `aroundBad`, `localBad` (at most 3 rounds), two rules of `DoublyLinkedList` that were never decided, and `SqrRoot` (always a timeout).
  All those that were proved are still proved, so no earlier result was wrong. Files that I no longer have could not be checked.
- **Empty proofs:** the ends of the 3 rules of `DoublyLinkedList`, of `upReqOk` and of 8 of the 9 rules of `BankAccounts` can be reached. For `emptyAccount` of `withdraw`, this is
  not decided (timeout, 170 s; the default settings stop with a solver error), so do not count that new proof yet.
- **Why 4 rules of `u.spec` are unknown:** `firstOk`, `firstBad`: arrays made with `new` before the loop. `snapshotOk`, `sharesOk`: they only call the function with an empty list, so no round
  can happen. The end of the round is then gone, and the writer takes the values of the loop as arbitrary, with a mark. With `CVL_LOOPS=0` Certora unrolls the loop instead.
