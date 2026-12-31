# Memory in kept loops: a wrong proof, and needless "unknown" (2026-12-31)

**Both are fixed** in the Certora fork, `59e86ec`. Sections 1 and 2 describe the state before (`54d3cc5`).

## Results after the fixes
- **Wrong proofs gone:** `afterReadBad` and `memBad` (a second one, found while testing) are refuted. No write is lost any more in the test programs.
- **Needless marks gone:** none of the rules of step 8c has a mark for memory any more. `dirtyBad` (28 s) and `airdropBadPays` (81 s) are refuted.
  On a busier machine, `airdropBadPays` once ran into a limit of 170 s.
- **23 rules on memory and late bugs** (`V`, `X`, `Y`, `Z`; `loops/memory-results.csv`): 15 refuted, 2 proved, as expected. 6 unsafe ones are unknown, all with an array from
  `new uint256[](k)`. At most 3 rounds, against Certora: 17 agree, the same 6 are unknown, none contradicts.
- **`LastAssertsAsAssumes`** turns the last assertion into an assumption, and the opened round leads there, too. The late bugs in `X.sol` show no harm from it.
  `StorageTypeBounder` was read: a further real use of a variable makes it give up, so ignoring annotations does no harm.
- **Earlier loop programs:** 152 of 156 files have the same content. The others are `fillBad` (still unknown) and `sumMemoryOk`.
- **Correction:** the earlier proof of `sumMemoryOk` did rest on a program with a lost write, against what I first wrote: a second loop copies the argument to memory. With
  the write, it is still proved (17 s). `payOk`, `mirrorOk` and three older files where memory matters (`P5`, `onlyPublic`, `onlyInternal`) are unchanged.

## 1. Wrong proofs are possible (since step 8a)
    uint256[2] memory a = [uint256(9), 9]; uint256 s = a[k % 2];
    for (uint256 i = 0; i < n; i++) a[i % 2] = i;
    return a[1] + s - 9;          // z.spec, afterReadBad: "always 9". Wrong for n = 2, but Ultimate says "correct".

- **Cause:** Certora's pass `SimpleMemoryOptimizer.removeUnusedWrites` drops a write to memory that no command reads later, and ignores annotations on
  purpose. In the opened loop, only our annotation at the end of the round says that the next round needs the memory. So the write is dropped.
  The comment in `LoopPoint` ("no pass drops what the program itself does not read") is wrong for this pass.
- **When:** only if the memory region has exactly one write that looks unused, and nothing in the program after it reads the region. Local variables, structs with
  fixed fields (Certora turns them into variables) and storage are not affected.
- **Seen:** wrong proof in `afterReadBad`. The write is also lost in `fillBad`, `dynArrayBad`, `dynFixedBad`, `twiceBad`, `afterReadDynBad`; there the memory is arbitrary at the
  start for another reason, and the result was "unknown".
- **Results so far:** of 314 different files with a kept loop that I still have, memory can influence a condition in 31. See the correction above for
  the proved ones among them.
  Files that I no longer have could not be checked.

**Fix:** count the entry and the end of a loop as a use in this pass (a few lines), correct the comment, and add `z.spec` and unit tests.
`removeDeadPartitions` also ignores annotations, but only drops memory that nothing reads at all, which is harmless. `StorageTypeBounder` ignores them, too; to be checked.

## 2. Needless "unknown"
- **Cause:** a value returned by a call is written to memory as a block. `cfg-smt` has no maps given by a formula, so the memory becomes arbitrary for the next
  round, with the mark `the contents of the memory in a loop`; also if nothing reads it any more.
- In the rules of step 8c, this happens 13 times. **10 times nothing reads the memory. 3 times it is read only behind the condition "is p between p and p + 32",**
  which is always true, so the old contents do not matter.

**Trial by hand** (marks removed, condition simplified; BADGER):

| Rule | Before | Trial |
|---|---|---|
| `airdropBadPays` (the fifth payment is not counted) | unknown | **violation found**, 126 s |
| `dirtyBad` | unknown | **violation found**, 29 s |
| `airdropPaysWhatItCounts`, `ghostFollows`, `dirtyOk`, `askOk`, `ownBad` | correct | correct, 21-41 s |
| `askBad`, `differBad` | unknown | unknown, because of the unknown call |

**Fix:** no mark (and no arbitrary value) for memory that cannot influence a condition, and simplify the condition. About 50 lines in `CfgSmtWriter`.

## Not solved by this
- Memory that was filled by a block copy and is really read in a later round, such as `new uint256[](4)` before the loop, stays arbitrary and marked.
- `U.sol` (not stored; memory arrays filled from calls): 2 of 7 rules (`snapshotOk`, `sharesOk`) stop with "not supported: the command AssignExpCmd ... 0x0 at
  the entry of a loop", and `cvl2cfg.sh` then delivered no file at all. Not investigated.
