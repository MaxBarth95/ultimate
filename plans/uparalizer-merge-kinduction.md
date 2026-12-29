# Merge KInduction and kinduction-no-guess into uparalizer

## Context

`uparalizer` stays the main branch for parallel verification, but lacks the newer k-induction work. This plan brings in exactly
two branches. **Upstream dev is not merged** (your decision), and neither is anything else.

| Source | Missing in uparalizer | What it brings |
|---|---|---|
| `KInduction` (492ff14889) | 16 commits | shrinking of the transition system, BMC after a last k, abduction, faster pc step composition |
| `kinduction-no-guess` (ea10a29975) | 1 more, on top of `KInduction` | k-induction never guesses the violated check; covers no longer end the analysis |

## Findings

- The simulated merge has no conflicts. `uparalizer` itself is only one commit ahead (`solve_time.py`, a plan tool), so the
  merged source code equals that of `kinduction-no-guess`.
- `kinduction-no-guess` contains `KInduction`, so one merge would bring both. I make two, so the history shows both branches.
- `kinduction-no-guess` is no longer on origin. The commit survives in `ultimate-strata` and a stale local ref, so I merge by hash.
- Default behaviour changes: shrinking is on by default after the merge. Abduction and BMC after a last k stay off.

## Steps

1. Build the current `uparalizer` as a baseline and copy the product to the scratchpad.
2. `git merge --no-ff 492ff14889` (KInduction), then `git merge --no-ff ea10a29975` (kinduction-no-guess). Untracked files stay
   untouched.
3. Check that `git diff ea10a29975 HEAD` shows only `solve_time.py`.
4. Build and test as below. Problems are fixed in small separate commits.
5. Save this plan with the results as `plans/uparalizer-merge-kinduction.md` and commit it.
6. Push to origin only when you say so.

Until step 6 nothing is published; the state before the merge is `6882a19b1f`.

## Verification

**Build**, from `trunk/source/BA_MavenParentUltimate`:
`mvn -T 1C clean package -Pmaterialize -DskipTests -Dtycho.localArtifacts=ignore`
(`package`, so the shared `~/.m2` is not changed). Compare the product's Ultimate jars with the modules' `target/*.jar` using `cmp`.
Run from copies in the scratchpad; the deployed tools are not touched.

**Unit tests:** `Library-KInductionTest`, `AbductEnumeratorTest`, `ViolationOfUnknownCheckResultTest`.

**End-to-end runs**, baseline against merged, parallel CEGAR with 1 TA and 1 k-induction worker, value analysis off:

| Input | Expected after the merge |
|---|---|
| `plans/kinduction-shrink-ts-examples/`: `shrink.c`, `shrink-route.c` | TRUE |
| same folder: `shrink-unsafe.c`, `shrink-unsafe-deep.c` | FALSE |
| small C programs with several error locations, calls and recursion, safe and unsafe | same verdict as the baseline, correct check named |

- One pass of the small programs with `--enable-assertions`.
- Each log is checked for crashes, the applied settings, and which worker decided. FALSE witnesses are checked with `--validate`.
- Timeout 600 s, one run at a time, times compared only on mains power.

**Not covered:** whether shrinking by default pays off across SV-COMP; that needs a BenchExec run before and after.

## Result (2026-12-29)

Merge commits `817fdb7d4a` (KInduction) and `ef0c8130b1` (kinduction-no-guess), no conflicts, no fixes needed. The difference to
`ea10a29975` is only `solve_time.py`. Both builds succeeded; no stale jars in either product (baseline: 70 jars compared).

**Unit tests:** all pass: `KInductionErrorStateTest` 19, `IteComparisonEncoderTest` 12, `AbductEnumeratorTest` 7,
`ViolationOfUnknownCheckResultTest` 5. Run with plain JUnit on the built classes, not through Tycho.

**End-to-end** (`svcomp-Reach-32bit-Automizer_Default.epf`)

| Program | Baseline | Merged |
|---|---|---|
| shrink.c | TRUE, 485 s | TRUE, 62 s |
| shrink-route.c | TRUE, 19 s | TRUE, 11 s |
| shrink-unsafe.c | FALSE, 15 s | FALSE, 10 s |
| shrink-unsafe-deep.c | FALSE, 66 s | FALSE, 19 s |
| multi, proc, rec (safe and unsafe), without and with `-ea` | as expected | same verdicts and lines |

- The five FALSE witnesses of the merged tool are confirmed by `--validate` (merged tool as validator).
- No worker crashed. An `AssertionError` at INFO in some logs, also in the baseline, is the losing worker being shut down.

**Deviation:** two to three runs ran at a time, and other jobs loaded the machine (load 11 to 21 on 8 cores). The times are rough;
shrink-unsafe.c and shrink-unsafe-deep.c were not run at the same time in both versions.

**Not tested:** 64 bit, bitvector settings, overflow and memory safety, covers end to end, SV-COMP scale.
