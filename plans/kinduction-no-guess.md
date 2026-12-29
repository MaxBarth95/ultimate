# k-induction must never guess which check is violated

## Context

When the base case is `sat`, k-induction works out the reached error state by asking the model for the truth value of
whole edge formulas (`PcTransitionSystem.getChainOfStep`). If one of these values is unreadable, `KInductionWaypoints`
takes the first error state and any letter into it, and reports that check as violated. In the Strata run this happened
in 5 of 9 violations. Your decision: **it should never guess**.

Second decision, passed on by the session `large-scale-strata-cfg-test`: *"if it cant figure it out it should say some
violated unsure which"*. Your approval of this plan confirms it.

## Findings

| Question | Answer |
|---|---|
| 1. Which values are needed? | Only one: which error state was reached. Today it is not a value of the model at all (`FINAL` merges all error states), so it is derived from edge formulas. A solver answer is read completely before it is parsed (`Executor.readAnswer`), so one bad answer does not disturb the next one. |
| 2. Is there an exact way? | Yes, without another query: a **marker constant** in the base case. I replayed core/e_0f6414bcdc by hand in the z3 of the run: the marker names `error#1` = `assert [a]`, the check Strata fails. In a second small example the marker was readable although z3 answered an edge formula with `(not (forall ...))`. |
| 3. Still undetermined? | UNSAFE with "some check is violated, not known which", no location (step 4). |
| 4. Covers | **Yes, the guess can report a reachable cover as a violated assertion** (from the code, not run yet): covers are final states like errors. There is a **second bug**: if k-induction correctly finds a cover, the main thread stops and marks all other checks "not analyzed", and `ResultSummarizer` then prints "proved your program to be correct" although no assertion was checked. |
| 5. Letter and error state | Error state: from the marker. Letter: only if known, or if all letters into this error state have the same source location (existing rule, gives the same target waypoint). Otherwise no witness. |
| 6. Other guesses | None found in the result or the witness. The rebuilt run (`KInductionCounterexampleBuilder`) tries values, but executes and confirms them. |

**Not known yet:** why parsing failed in core/e_0f6414bcdc and e_228e574a05. The log drops the cause. z3's answers in my
replay are well formed, and the parser of the run accepts these kinds of formulas. The fix does not depend on it.

## Changes

New branch `kinduction-no-guess` from `KInduction`, own worktree. Paths below are in `Library-KInduction` or
`TraceAbstraction`.

1. **Marker (new class `encoding/ErrorMarker`).** One constant `ki_error`, one number per error state. In the last step of
   the base case, each target `pc' = FINAL` of error state `i` also says `ki_error = i`. Every path the model satisfies
   ends in the marked state, so the value is exact.
   - `PcTransitionSystem.step` gets an overload with the marker; `KInductionQuery` builds a marked last step for the base case.
   - **The step case gets the same term as today.** For k > 1 the last step is therefore built twice.
   - With only one error state there is no marker: the state is known, and the queries stay as they are today.
2. **Reading (`KInduction.ask`, `readChains`).** Read the marker first, in its own `get-value`, then the pc values, then the
   chains. `getChainOfStep` only accepts a chain into the marked state, so chain and marker cannot disagree. A failed
   read is logged with its full cause. `ToolchainCanceledException` and `Error`s propagate.
3. **`KInductionWaypoints`.** Remove `someErrorState`, `anyLetterInto`, `mErrorStateGuessed`, `mTargetGuessed` and their
   getters. It gets the exact error state. Levels: `FULL`; `TARGET_ONLY` (letter known); `EMPTY` (check known, letter not:
   UNSAFE at this check, no witness file).
4. **"Some check is violated" (new result class `ViolationOfUnknownCheckResult`, in `Library-UltimateCore`).** No location and
   no execution. Used only if the marker cannot be read, e.g. because the solver died.
   - Text: `some check is violated, but it is not known which of the N checks`. If all N are of the same kind, it names the kind
     (e.g. `overflow possible`), since that is certain and `Ultimate.py` reads it.
   - `ResultSummarizer`: INCORRECT, so `RESULT: Ultimate proved your program to be incorrect!`. All checks without a result
     are listed as `NotAnalyzedResult`.
   - `WitnessPrinter`: logs a warning and writes no witness, neither a violation nor a correctness one.
   - Hooks in `CegarLoopResultBuilder`/`CegarLoopResult`, `CegarLoopResultReporter`, `TraceAbstractionStarter`,
     `SafetyCheckerOverallResultEvaluator`, and in both callers (`KInductionWorkerThread`, `NwaCegarLoopWithKInduction`).
   - Known limit: for memory safety with mixed kinds, `Ultimate.py` prints `FALSE(NONE)`, since the subproperty is unknown.
5. **Covers.** k-induction gets a predicate "is reaching this state a violation?" (default: yes).
   - Marker names a cover: register it as reached, leave its target out of the last step, ask the **same k** again. The search
     goes on for real violations or a proof. This also fixes the second bug.
   - Later step cases then do not contain this target either: a smaller formula, as with shrinking. Nothing else changes there.
   - A proof after a reached cover gets no correctness witness invariants, because the whole system does reach `FINAL`.
   - Marker unreadable and covers are left: ask the base case once more without covers. `sat`: "some check is violated".
     Otherwise no verdict, and the other worker goes on.
   - A rebuilt run (overapproximated programs) that ends in a cover is never reported as a violation.
   - `Spec.COVER` does not exist on `KInduction`. This branch gets the mechanism and its unit tests; the line that checks for
     `COVER` goes into the combined Strata copy.
6. **Parse failure.** Find the cause with the new log output. If it is a small error in the answer grammar, I propose the fix
   separately; it is not part of this change.

## Cost

- No additional solver query in the normal case. One constant and one equation per error state in the base case, if there are at
  least two error states.
- One additional query for each reached cover, and one if the marker is unreadable while covers are left.
- C programs with several error locations get a slightly different base case, so z3's times can change. I measure this.
- Some violations lose their witness: those whose letter was guessed before.

**Alternative, not recommended:** ask for the marker only after a failed read. Then normal base cases stay unchanged, but the second
query is asked exactly for the hard programs with quantifiers, where it can return `unknown` or not finish.

## Tests

**Unit tests (`Library-KInductionTest`, z3 with small hand-built systems)**
- one unreadable value (throws, or returns a `forall`): error state exact, target only if known
- unreadable marker: undetermined, no state named
- two error states, both orders; error in the second step; one error state: query without marker
- the step case term is the same with and without marker
- several letters with different locations into one error state: no target
- reached cover: next query at the same k without it; then violation, proof, and unreadable marker with a cover left

**Result tests:** `ResultSummarizer` and `WitnessPrinter` with the new result: INCORRECT, no check named, no witness. For an end-to-end
run of this output, a scratch copy of the tool gets a marker read that always throws; this is not committed.

**Strata** (own combined copy: `strata-kinduction` 2dd1ebbc05 + `tools/transfer-fix.patch` + this branch)
- the five programs. Expected for e_0f6414bcdc: `assert [a]`, or cover `c` as reached first and then `assert [a]`. For all five I compare
  with Strata by line, since the label `assert(43)` occurs twice. A named check that Strata proves counts as a failure of the fix.
- the four violations that were not guessed: still UNSAFE
- reachable cover without a violated check: never UNSAFE, cover reported as reached, assertions really checked
- reachable cover and a violated assertion: exactly this assertion is reported

**C** (`--enable-assertions`, k-induction alone and parallel; old and new tool)
- several error locations, safe and unsafe, also with loops, calls and recursion; integer and bitvector
- existing k-induction programs and `trunk/examples/witness-checking`: same verdicts; validate the witnesses
- base case times, old against new

**Machine rules:** plugin-wise builds, one Ultimate at a time, product jars compared with target jars, at least 10 GB free (45 GB now). The
two running measurements are not touched. Timing comparisons only after they have finished.

## After approval

Save this plan as `plans/kinduction-no-guess.md` in the new worktree, and update the memory "Verdict over witness" and the
`ultimate-witnesses` skill text, which still describe the guess. Nothing is committed, pushed or merged without your word.

## Deviations and results (2026-12-29)

**Deviations**
- A reached cover is registered while other workers are still running, so the methods of `CegarLoopResultBuilder` are
  synchronized, and `getResult` copies the results.
- If the solver dies while the model is read, the `pop` after it failed and lost the violation, also before this change.
  Now a violation that is certain stays. With a cover left the failure is thrown, since another query is needed.
- An overapproximated program reports a reached cover as UNKNOWN, since the model may be spurious.
- `WitnessPrinter` has no test project; its behaviour with the new result was checked by running the tool.

**The five guesses, compared with Strata by line**

| Program | Before | Now |
|---|---|---|
| core/e_0f6414bcdc | line 3, Strata: pass | line 7 `a`, Strata: fail |
| core/e_228e574a05 | line 5, Strata: pass | line 8 `headOr_terminates_unapplied_0`, Strata: fail |
| laurel/e_a85355d43e | line 1208, Strata: pass | line 1292 `assert(325)`, Strata: unknown |
| laurel/e_19496c2431 | line 1272, Strata: unknown | the same, now read from the model |
| laurel/e_b1f673f9f8 | line 1430, Strata: pass | line 1350 `assert(43)`, Strata: unknown |

**Covers.** Before, a reached cover ended the analysis, and a program with a violated assertion was reported as correct.
Now the cover is reported as reached and the assertions are checked.

**Not known:** why the parser failed on two answers of z3 (core/e_0f6414bcdc, core/e_228e574a05). It did not happen again.
The log now gives the full cause.
