# `requireInvariant` in a hook in a loop (design, 2026-12-31)

Nothing is implemented. Today such a loop is unrolled, with the reason in `run.log`.

## Is it worth it?
**Little, by the specs I have.** Of 458 specs (both benchmark repositories and Certora's public tests), 4 use `requireInvariant` in a hook, directly or through a
CVL function, and only `SortedArray` has loops. There I expect violations beyond the loop limit rather than proofs (see the trial).

## What Certora does
    hook Sload uint256 v price[KEY uint256 i] { requireInvariant positive(i); }

By default (`requireInvariantsPreRuleSemantics`) this does **not** assume `positive(i)` at the hook. It means: `positive(i)` held **at the start of the rule**.
Certora guesses a value `p` at the start, assumes `positive(p)` there (`RequireInvariantTransformer`), and assumes `p == i` at the hook. An unrolled loop has a
copy of the hook, and so a `p` of its own, for each round.

## Why it is dangerous in a kept loop

| If the exporter ... | then |
|---|---|
| keeps one `p` for all rounds | only runs that access the same `i` in every round are left: **wrong proof** |
| assumes the invariant at the hook, about the current state | rounds after a write that breaks it are cut off: **wrong proof** |
| assumes it at the start for all values (`forall`) | more is assumed than the spec says: it would hide that the invariant fails elsewhere, **wrong proof** |
| leaves the assumption out | nothing is lost, but **false alarms** |

## Design: a copy of the state at the start
Do not move the assumption out of the loop; evaluate it there, on a copy of the state at the start:

1. **At the start** (`CVL_ASSUME_INVARIANT_TARGET`, where Certora would put the assumption): `price_start := price`, for each storage variable, ghost and balance
   that the invariant reads.
2. **At the hook:** `p` gets a new value in each round (step 8b already does this for unset variables of hooks), then `p == i`, then the code of the invariant
   with `price_start` instead of `price`.
3. The copy is never changed, so for the loop it is a constant and nothing has to be carried.

Place: in `CfgLoops.addHooks`, after `HookInliner` and before `RequireInvariantTransformer`. `requireInvariant` outside of kept loops stays Certora's.
Certora copies the whole state in the same way for `lastStorage`, so such assignments are nothing new for the later passes.

**One difference to Certora:** it assumes `positive(p)` for some `p` also in runs that never reach the hook. If the invariant holds for no value at all, Certora
cuts off all runs, and we only those that reach the hook. So we assume less, which cannot give a wrong proof.

### Points to get right
- **The same keys.** The exporter may address one map by `i` and another by the hash of `i`. In my first trial I overlooked this for the copy, and a correct rule
  became "incorrect". Copy and original must have the same kind of keys; check it in the exported file.
- **Types:** the copy of a ghost of type `uint8` needs its range, too, or there are false alarms as before the fix of step 8b.
- **Not a ghost:** the copy must not count as one, or unknown calls give it an arbitrary value and reverts restore it.
- **The code of the invariant** must only read the state and its own variables. Anything else is refused by name.

### Still unrolled
Invariants that call functions of a contract (`balanceOf(a) <= total()`), use `sum`, or are `strong`; and `-requireInvariantsPreRuleSemantics false`.

## Trial by hand
`loops/S.sol` and `loops/s.spec` have the assumption written into the contract, with the start state in `old`. That `old` equals `price` at the start was added to
the exported files, there with plain keys for both. BADGER:

| Rule | Expected | Result |
|---|---|---|
| `sumOk`: all prices are positive, so the sum is at least n | correct | proved, 17 s |
| `countOk`: all n values that are read are positive | correct | proved, 16 s |
| `sumBad`; `countBad` (needs 5 rounds) | incorrect | found, 15 s and 18 s |
| `zeroesBad`: trap, a round writes 0 and the next one reads it | incorrect | found, 19 s |
| `movesBad`: trap, two rounds read different places | incorrect | found, 13 s |
| `removeOk`: `SortedArray.remove` keeps the array sorted | correct | **timeout, 170 s** |
| `removeBad`: the same with a wrong bound | incorrect | found, 20 s |

The end of all 8 rules can be reached, so no proof is empty. As expected, rules about loops that only read are easy, while `removeOk` needs a statement about all
elements that are still to come (`forall`), which Ultimate does not find.

## Tests before it counts as done
- The rules above with a real hook; on reading and on writing; two `requireInvariant` in one hook, and two hooks in one loop; nested loops; a loop that is never
  entered; the same hook in and after a loop; invariants about ghosts, also with narrow types, and with `forall`.
- Both traps, and an invariant that holds for some elements only.
- The copy left out on purpose, or taken from the current state: the traps must notice it.
- At most k rounds against Certora with `loop_iter` k. All earlier exports without `requireInvariant` in a loop stay identical.
- `SortedArray`, with a bug that shows only after more rounds than Certora unrolls.

## Size
About 100-150 lines in the fork (estimate): `HookObstacle` looks into the invariant instead of refusing it, and `addHooks` makes the copies.
