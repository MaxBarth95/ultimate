# Arrays created with `new` before a loop (2027-01-01)

**Implemented** in the Certora fork, `5736f0b` (`ZeroCopies.kt`, `CfgSmtWriter.kt`). The design and its trial by hand follow below.

## Results
| Rules (BADGER) | Result |
|---|---|
| The 8 earlier "unknown" rules, and `fillBad` of `m.spec` | all as expected, 14-32 s |
| `n9.spec`, 15 rules | 11 as expected; 4 unknown: `realOk`, `realBad`, `innerBad`, `bytOk`, for the reasons below |
| `o.spec`, 16 rules with traps | 14 as expected; `sourceOk`, `sourceBad` unknown: a copy of arguments, which has to stay marked |

- **Against Certora**, at most 3 rounds (`n9k`, `ok`, `ou`): it confirms the expected answer of all 31 rules.
- **No wrong answer.** The end of every rule can be reached, except for the 4 rules with a marked copy of arguments, where this is unknown, too.
- **Other loop programs:** 236 files of 9 specs exported again. 230 are as before; the 6 others belong to `fillBad`, `firstOk` and `firstBad`, as intended.
- 37 unit tests pass, 3 of them new.

## Differences to the design
- **Nothing is undone.** If target and source are both zero in the range, the copy changes nothing, and the result is the target. A write inside the range makes the condition false.
- **Branches before the loop** work, too: an array that is written only in one case (`either`).
- **Target not zero** is covered by unit tests only. In the Solidity programs I tried, Certora puts older contents into a memory region of its own.

# The design

## Cause
Solidity clears the memory of `new uint256[](n)` with a block copy from calldata, from a place at or after its end, where everything is zero:

    M1 := LongStore(M0, 0xa0, calldata, 0x44, n * 32)        // M0 is zero everywhere, calldata is zero from 0x44 on

The exporter has no array for a block copy. A loop needs one at its start, so the memory becomes arbitrary, with the mark `the contents of the memory in a loop`.
But zeros copied onto zeros change nothing: `M1` is simply `M0`.

## Proposal
In `CfgSmtWriter`, for a `LongStore` whose target is zero everywhere but for a known list of writes, and whose source is zero in the range:

1. **Target:** the zero array again. Earlier writes inside the range are undone: `(ite (in range) m (store m place value))`.
2. **Is the source zero?** A condition is computed from its formula:
   - calldata is zero from its size on: `from >= size`
   - a write or copy into calldata must lie outside the range, e.g. `68 + length <= from`
3. **The condition is clear when exporting** (sizes are constants): nothing else to do, the result is exact.
4. **It is not clear** (as for `new uint256[](x.length)`): an error location of its own behind a marked edge, as for the limit on hashes. If Ultimate shows that it cannot be
   reached, the answer is exact. If not, it is "unknown", with a reason. Only if the memory can influence the rule.
5. Everything else stays as it is: arbitrary and marked.

No quantifiers, no change of `cfg-smt` or of Ultimate. About 100 lines and unit tests (estimate).

**Not a branch that rejoins:** one edge with the exact array and a marked one next to it does not work. Ultimate merges the two, and the mark then holds for both (`copyBad` stayed unknown).

## Trial (BADGER, default settings)

| Rules | Today | By hand |
|---|---|---|
| 8 from earlier (`dynArrayBad`, `dynFixedBad`, `seenBad`, `seenDynBad`, `twiceBad`, `afterReadDynBad`, `firstOk`, `firstBad`) | unknown | all as expected, 13-32 s |
| `loops/n9.spec`, length from an argument: `fillBad`, `untouchedOk`, `untouchedBad`, `twoOk`, `twoBad` | unknown | all as expected, 14-17 s |
| `copyBad`, length of an array argument, with the error location | unknown | as expected, 15 s |
| `fillOk`, `copyOk` | correct | correct, 15-17 s |
| `copyOk` with a wrong condition on purpose | - | unknown, so not a wrong proof |

The trial set the zero array by hand. The detection in the exporter does not exist yet, and undoing earlier writes (1) was not needed in any of these rules, so it is untested.

## What stays unknown
| Case | Rules | Why |
|---|---|---|
| `new` **inside** a loop | `innerBad`; also `freshBad` of `q-memory.spec` | the old memory is arbitrary, not zero |
| Arguments copied to memory (`uint256[3] memory a = x`) | `realOk`, `realBad` | a real copy, not of zeros |
| Single bytes (`bytes`) | `bytOk` | bit operations without an exact integer form; not a matter of `new` |

For the first two, I tried the exact contents as an assumption with `forall`. `realOk` is proved, but for `realBad` and `innerBad` BADGER stops with a solver error and the settings for quantifiers time out (70 s).
So this would add proofs, but no violations. Not recommended now.

## Is it worth it?
- Of the 297 contracts in the two benchmark repositories, only one uses `new` for an array, with length 0. So the evaluation will hardly change.
- Certora's own tests use it in many places, mostly `new T[](x.length)`, which is the usual form for returned lists.
- Arrays of structs already work: the compiler clears them in another way (`structsBad`).

## Tests
- `n9.spec` and the 8 rules above, each with safe and unsafe versions; `structsBad`, `realDynOk` as before.
- Must not be proved: a second `new` over memory that was written, a source that is not zero, a range that touches a write.
- At most 3 rounds, against Certora. Other exported files must be identical.
