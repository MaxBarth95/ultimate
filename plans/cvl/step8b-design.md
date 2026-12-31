# Step 8b: loops whose storage has hooks (design, 2026-12-31)

**Done, see `step8b-results.md`**, which also says where the design was wrong. It is about hooks only. Loops with calls to other contracts or with summaries stay unrolled.

## Goal
Keep a loop although a hook of the spec runs in it, as in `DoublyLinkedList` and `SortedArray`:

    hook Sstore currentContract.total uint256 v { seen = v; writes = writes + 1; }
    for (uint256 i = 0; i < n; i++) total = i;

Here `seen` and `writes` are ghosts, variables of the spec. Each round changes them, so they have to be carried from round to round like `i`.

## What makes it dangerous
Today a loop is opened before the hooks are in the code, so nobody has said that `writes` belongs to the loop.

| If the exporter ... | then |
|---|---|
| forgets that a ghost is carried | each round sees the value from before the loop: **wrong proof** |
| carries a variable that is new in each round | round 2 sees the value of round 1: **wrong proof** |
| lets a variable be arbitrary although it is carried | behaviours that do not exist: **false alarm** |

The second one is real, not theory: for `mathint any;` in a hook, Certora writes no command at all (`compileDeclarationCmd`). Two uses of the hook are two
variables, so they may differ (checked with an export). In a loop that is kept, there is one use, so `any` would be the same in all rounds.

## Design: decide after the hooks are in the code
1. **Before** (`CfgLoops.open`, as today): a hook on storage is no longer a reason to unroll. The loop is opened as one round with arbitrary values.
2. **New step right after Certora's `HookInliner`:** now all commands of the round are there. The program still has no cycles, so nothing has to be guessed.
   Each variable that the hook code of the round reads or writes falls into the first case that fits:

| Variable | Treatment |
|---|---|
| always set in the round before it is read | nothing to do |
| never changed in the round, and set before the loop on all ways, or an input of the rule (ghost, storage) | a constant, nothing to do |
| a ghost or storage that the round changes | carried: added to the `LoopPoint`s ENTRY, HEAD and BACK, with an arbitrary value at the head |
| a local variable of the hook that nothing sets | new in each round: an arbitrary value at the head, not carried |
| anything else | **refused by name** |

3. **Check in the writer** (`ClosedProgram.unclear`), independent of step 2, on the final program: whatever a round changes and a later one, or the code after the
   loop, reads must be carried; whatever is read in a round without being set must be a ghost, storage or set before the loop. Otherwise the rule is refused.
   This check exists for the code of contracts; new are the hooks and the unset variables. A mistake in step 2 then costs an export, not a wrong proof.

**Why right after the hooks, and not at the end:** the passes in between would see a round that starts with the old value of the ghost, and could draw wrong
conclusions from it. With the arbitrary value in place, what they conclude holds for every round. Certora assumes the axioms of a ghost again after each
assignment (`AxiomInliner`), also after this one; the writer already moves assumptions at the entry of a loop into each round.

## Refused at first
- `sum` and `usum` over ghosts: Certora adds helper variables for them later (`GhostSumInstrumenter`). None of the official examples with loops uses them.
- Hooks that call functions of a contract, hooks on instructions, strong invariants, Foundry.
- For these, loops are unrolled as today wherever `open` can tell, so nothing gets worse. A rule that only step 2 or 3 refuses needs a second export with
  `CVL_LOOPS=0`; `cvl2cfg.sh` says so. **Difference to today:** such a rule fails with a message instead of being unrolled silently.

## What to expect
I wrote the hook bodies into a contract by hand (`loops/G.sol`, `g.spec`), which is what the export would look like (120 s, BADGER):

| Rule | Result |
|---|---|
| `syncOk`: the ghost equals the storage after the loop | proved, 30 s |
| `mirrorOk`: a ghost map equals an array after the loop | proved, 83 s |
| `writesBad`, `mirrorBad`: bugs that need 5 rounds | found, 40 s and 31 s |
| `writesOk`: the hook runs exactly n times | timeout |

So ghosts that follow the storage look feasible. **I do not expect proofs for most of `DoublyLinkedList` and `SortedArray`:** they need loop invariants over all
elements (`forall`), which Ultimate rarely finds. There, the gain would be real violations beyond the loop limit.

## Tests before it counts as done
- Safe and unsafe pairs: the rules above with real hooks; hooks on reading and on writing; the old value in a hook; two hooks in one loop; nested loops; a
  hook in the loop and one after it; `break`; a revert in the loop; a ghost with axioms; an assert in a hook.
- Traps that must never be proved: the unset local variable; a ghost that is only read in the loop but changed after it; one ghost depending on another.
- The writer's check: leave each carried variable out once, on purpose. Every such file must be refused.
- Exported loops unrolled k times (`unroll.py`) against Certora with `loop_iter` k.
- All earlier files without hooks in loops stay identical.

## Size and order
About 200-300 lines in the fork (estimate), mostly in `CfgLoops.kt`:
1. the check in the writer with its tests, 2. the new step after `HookInliner`, 3. the programs and the comparison, 4. the two official examples.
