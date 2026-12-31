# Step 8b: loops whose storage has hooks (results, 2026-12-31)

Loops stay loops although hooks on storage run in them, as designed in `step8b-design.md`.

## Differences to the design
- **`requireInvariant` in a hook: such loops are unrolled.** Certora moves the assumption to the start of the rule, for a value guessed there. In a kept loop
  this is one value for all rounds, so all rounds but the first could be cut off: a wrong proof. The design had missed this. `SortedArray` needs it.
- **The check for forgotten variables had to move** to the point before each assignment gets a variable of its own. After that, a forgotten ghost looks like
  a constant. It shares its analysis of the loop with the step that adds the ghosts, so it is not fully independent; two unit tests leave out a ghost and a
  local variable on purpose, and both are refused.
- **A hook variable without a value** gets its arbitrary value at the start of each round.

## An older bug: ranges of types
Ghosts of narrow types, such as `uint8` or `address`, could be any integer, also without loops: a possible false alarm. Certora assumes the range only when it
calls the solvers. The writer now assumes the same, also for storage that the spec reads directly. `ghosts/types.spec`: all 12 rules as Certora.
Results from before may contain such false alarms or needless "unknown"; they were not all repeated.

## Results
**Own programs** (`loops/K.sol`, `k.spec`, `k-assert.spec`; BADGER, 100 s, busy machine). Certora can prove no rule with a loop here, because of its loop limit.

| | Rules | As expected | Timeout | Wrong |
|---|---|---|---|---|
| any number of rounds | 21 | 19 | `copyOk`, `nestedBad` | 0 |

- They include bugs that need 5 rounds, and three traps that must not be proved (unset variable, ghosts depending on each other, a ghost changed after the loop).
- The end of all 19 rules in `k.spec` can be reached.
- **At most 3 rounds, against Certora** with `loop_iter` 4: 18 rules (without `readsOk`), once with bugs in reach and once without:
  34 of 36 agree, 2 (`copyOk`) time out.
- `k-unrolled.spec`, `k-sum.spec`: loops with `requireInvariant`, a call or a sum in a hook are unrolled, with the reason in `run.log`.
- Files of L and M, and those of H without the hooked loop, are identical to before.

**Official examples**

| Example | Result |
|---|---|
| `DoublyLinkedList` | `insert_adds_new`, `insert_preserves_old`, `insert_does_not_revert` **proved for any number of rounds** (26-33 s, ends reachable). Certora reports its loop limit. The invariants `nextPrevMatch` and `inList` for `insertSorted` time out (170 s) |
| the same with bugs in round 6 | all 3 found (47 s, 65 s, 84 s; in an earlier run, the last one timed out after 110 s) |
| `BankAccounts` | the 8 invariant checks are still proved; the rules whose loops are newly kept time out |
| `SortedArray` | unrolled, because of `requireInvariant` |

For `DoublyLinkedList`, the Default settings are better than the Quantifiers ones, although its spec has `forall`: the scripts already choose Default for files with loops.
