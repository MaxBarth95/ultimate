# C: k-induction up to k = 3, then BMC on a transition system that shrinks with every unrolling

Branch `kinduction-bmc-shrink`, worktree `/home/max/Documents/GIT/ultimate-fork/ultimate-kinduction-bmc-shrink`. It is based on
`kinduction-shrink-ts` (plan A, commit a8bfe2baba), so A's shrinking infrastructure is available:
- `ILiveAbstraction` (was `ILiveLetters`), `TransitionSystemShrinker`, `PcTransitionSystem.restrictTo`, `KInductionQuery.retire()`, `KInduction.shrink(k)`
  in Library-KInduction;
- `LiveAbstractionPublisher` (was `LiveLetterPublisher`) in TraceAbstraction.

Read `plans/kinduction-shrink-ts.md` first: A's design, results and open issues.

## The idea (from the user)
- In parallel trace abstraction, the k-induction worker runs plain k-induction (base case, forward condition, step case) only up to
  **k = 3**.
- From then on it does **BMC only**: unroll the transition system one step further at a time, without end, asking only the base
  case (and the forward condition, see below).
- Before **every** unrolling it shrinks the transition system to the edges TA's latest abstraction still uses.

## Why (findings from A's run on `plans/kinduction-shrink-ts-examples/shrink.c`)
- TA's refinement 6 made E2's region dead at about 21 s. The k-induction worker still sat in the step case of k = 17 on the old
  system until 89 s, because `shrink(k)` is only checked at the top of each k. On the shrunk system, the forward condition decided at
  once (0.04 s).
- So most of the time went into the **step case**, which is the expensive query and rarely succeeds for large k. Base case and
  forward condition stayed cheap.
- A's issue 3: when the system shrinks, A retires the old query (guard asserted false) and re-sends every step of the smaller
  system. Old steps stay in the solver.

## Points to settle in the plan
1. **Do old steps have to go at all?** Consider keeping the steps already asserted (built on the larger system) and building only
   the new step `k+1` on the shrunk system:
   - Every feasible error path uses only live edges at every step, so it is still a path of the mixed unrolling: BMC stays complete
     for errors.
   - Every path of the mixed unrolling is a path of the original system, so a SAT base case is a real error.
   - The forward condition on the mixed unrolling: is "every run that can still reach an error ends or reaches FINAL within k" still
     sound for safety? A's argument for the shrunk system should carry over, but check it.

   If so, BMC needs no `retire()` and no re-sending, which also removes A's issue 3. Otherwise, compare with restarting the solver on
   a shrink (`KInductionQuery.solverRestarted()` exists).
2. **The forward condition.** BMC alone only finds bugs. With the forward condition after every unrolling, it also proves programs
   whose shrunk system is bounded, as in shrink.c. Keep it.
3. **k = 3 as a setting or a constant?** Follow the rules: a setting, off by default, with the threshold as a setting value.
4. **Interrupting a running query** when the live letters shrink. This was delay 2 in A; BMC queries are much cheaper, so it may not
   be needed. The probation mechanism (`setInterrupter`, `ExternalSolverInterrupter`, solver restart) exists if it is.
5. **The invariant supplier and probation** become pointless once there is no step case. Decide whether to stop the supplier when BMC
   starts, or to keep it for the forward condition.
6. **Witnesses.**
   - A FALSE result keeps today's counterexample path.
   - A TRUE result from the forward condition gets what A does today: Houdini on the whole system.
7. **Interplay with TA:** the main thread only publishes live letters after a refinement. Is that often enough, or should BMC also
   use the counterexamples TA has refuted?

## Rules (from `/home/max/Documents/GIT/ultimate-fork/ultimate/.claude/skills/ultimate-build-test/SKILL.md`, read it)
- No caps or budgets "to be safe"; throw on unsupported cases.
- New features go into new classes, with hooks only in existing ones.
- Settings go in `TraceAbstractionPreferenceInitializer`, off by default; the CLI flag is derived from the label.
- `TAPreferences.java` and `TraceAbstractionPreferenceInitializer.java` use **CRLF** line endings. Keep them.

## Testing
- Compile with `mvn -o -q compile` in Library-KInduction and TraceAbstraction.
- Patch a scratch copy of a deployed `UAutomizer-linux` with `fast-rebuild.sh` and run with `run-automizer.sh`. Both scripts are in the
  skill's `scripts/` folder.
- Flags: parallel CEGAR loop, 1 TA worker, 1 k-induction worker, value analysis off. Add A's shrink flag and C's new setting.
- Test programs:
  - A's examples in `plans/kinduction-shrink-ts-examples/`: `shrink.c`, `shrink-unsafe.c`, `shrink-unsafe-deep.c`.
  - `proc.c`, `proc-unsafe.c` and `rec.c` from `/tmp/claude-1000/s/701100985917/scratchpad/c/`.
- Compare with A's results:
  - shrink.c TRUE in about 100 s, decided by k-induction's forward condition at k = 17;
  - shrink-unsafe-deep.c FALSE by k-induction at k = 62.

  Check in the log which worker decided. Validate the witnesses with `--validate`.
- Commit, and push to origin (`git push -u origin kinduction-bmc-shrink`) once the user agrees.

# Plan (approved 2026-12-16)

### Context

In A's run on `shrink.c`, TA made E2's region dead at about 21 s. KI then spent until 89 s in the step case of k = 17
on the old system, because it only shrinks at the top of each k. On the shrunk system the forward condition decided at
once. Step cases at large k are expensive and rarely succeed. Base case and forward condition stay cheap.

C runs plain k-induction only up to a threshold (3). After that it runs BMC: base case plus forward condition, and it
shrinks before every unrolling. **Reuse A's code** (`ILiveAbstraction`, `TransitionSystemShrinker`, `PcTransitionSystem.restrictTo`,
`LiveAbstractionPublisher`, A's shrink setting and hooks; before 2026-12-18 `ILiveLetters` and `LiveLetterPublisher`). Add only thin hooks and new overloads, never changed signatures,
so C merges cleanly on top of A.

### Decisions on the open points

1. **Old steps stay (mixed unrolling, no `retire()` in BMC).** On a shrink, keep the steps already asserted. Every new
   step is built on the current restricted system, which `KInductionQuery.prepare` → `mSystem.step(...)` already does,
   since `restrictTo` mutates the shared system.
   - *SAT is real:* every step of the mixed unrolling is a sub-formula of the original step, so a model is a run of the
     original system.
   - *Completeness and forward soundness:* every feasible error path π uses only live edges at every position. That
     makes π a path of every mixed unrolling. If π has m steps, the base case for m was SAT, so m > k. Then π's
     k-prefix (no FINAL) satisfies the forward condition for k. So forward UNSAT plus base cases UNSAT means no error.
     The argument is per edge, not per position, so it carries over unchanged. The same argument would even hold for
     the step case.
   - *Precision cost:* old steps admit more paths. In `shrink.c` (E1's bounded loop before E2's unbounded one), a path
     that enters E2's region in an old step gets stuck at the first restricted step. So the forward condition should be
     UNSAT at about max(k at the shrink, E1's bound), not later.
   - For k ≤ threshold, keep A's retire-and-resend. It costs at most 3 steps, and the step case gains from a fully
     shrunk system.
   - This also removes A's issue 3 for BMC.
2. **Forward condition:** keep it after every base case. It is unchanged (`askForward`).
3. **Setting:** a new int in `TraceAbstractionPreferenceInitializer`, label
   `Last k with a k-induction step case in Parallel Trace Abstraction`, default `0` = off (step case at every k).
   - CLI: `--traceabstraction.last.k.with.a.k-induction.step.case.in.parallel.trace.abstraction 3`.
   - It does not depend on A's shrink flag. Without shrinking it is plain BMC plus forward condition.
   - CRLF in `TAPreferences.java` and the initializer: edit with the Edit tool, then check with `file`.
4. **No interrupt on shrink.** The live abstraction is looked at before every unrolling. Log the time of each BMC base case
   and forward condition. If a single query after a shrink takes long, revisit and reuse the existing
   `ExternalSolverInterrupter` / `solverRestarted()` path.
5. **Invariant supplier (user: stop it).** In BMC, base case and forward condition start at INIT, so invariants change
   no answer.
   - From k = threshold + 1 on, KI:
     - clears `mInjectedInvariants`;
     - stops calling `collectInvariants()`;
     - no longer reports queries (`queryStarted`/`queryFinished`), so probation cannot interrupt them;
     - calls a new default hook `IInvariantSupplier.stepCasesOver()` once.
   - `InvariantSubscription` implements the hook with a volatile flag and a package-visible getter. `InvariantSupplier`
     stays untouched (the other session changes it).
   - `ParallelNwaCegarLoop` keeps the subscriptions it hands to KI workers (in `setUpWorkerThread`). At the top of each
     `iterateMain` iteration, when all of them have the flag, it calls the existing
     `stopInvariantSupplier("every k-induction worker only does BMC")`.
   - Latency: the stop happens at the main thread's next wake-up, i.e. the next TA result. That is fine.
   - A crashed KI worker never sets its flag, so the supplier keeps running, as it does today.
   - Witness candidates collected before the stop stay usable (`getWitnessCandidates` reads the last snapshot).
6. **Witnesses.**
   - FALSE: today's path. `readChains` must use, for each step, the restriction that step was built with. A mixed
     model may lie on edges disabled after its old step was built, and walking it with the current restriction would
     fail or query undeclared constants.
   - TRUE: A's behaviour. `hasShrunk()` → Houdini on the whole system. In BMC `mProofInvariants` is empty.
   - `KInductionCounterexampleBuilder` (no-waypoint mode) does not use the restricted steps; only check it in the tests.
7. **Interplay with TA:** no change. The live abstraction can only change when the abstraction changes, i.e. at a refinement,
   and A already publishes after each one. Using refuted counterexamples directly would be a different mechanism and
   is out of scope.

### Changes

Library-KInduction (`trunk/source/Library-KInduction/src/.../lib/kinduction/`):
- **New `BmcSchedule`**: holds `lastStepCaseK` (0 = never BMC) and answers three questions:
  - `asksStepCase(k)`;
  - `keepsStepsOnShrink(k)`;
  - `isBmc(k)`, which also logs the switch once.
- `KInduction`:
  - A new constructor overload with an extra `BmcSchedule` (or int). A's liveLetters constructor delegates with "off".
  - Hooks in `kInduction()`: skip the step case when `!asksStepCase(k)`; at the switch, clear the invariants and call
    `stepCasesOver()`; BMC base queries go through an unwatched retry loop like `askForward`.
  - Hook in `shrink(k)`: only `retire()` and the new query when `!keepsStepsOnShrink(k)`; otherwise only log.
  - Log per k: `KInduction: k=%d - BMC ...` with the times.
  - Class javadoc paragraph on BMC and the mixed-unrolling argument.
- `KInductionQuery`: record the disabled-edge snapshot of each step it builds (base start, middle by index, last,
  only). New getter `restrictionOfBaseCaseStep(j, k)`.
- `PcTransitionSystem`:
  - `getDisabledEdges()` returns a clone.
  - A `getChainOfStep(..., BitSet disabled)` overload; the existing method delegates with the current set.
  - `nodesThatLeadTo`/`walkFrom` take the BitSet instead of calling `isDisabled`.
- `KInduction.readChains`: passes `mQuery.restrictionOfBaseCaseStep(j, k)`.
- `IInvariantSupplier`: `default void stepCasesOver() {}`.

TraceAbstraction (`trunk/source/TraceAbstraction/src/.../traceabstraction/`):
- `preferences/TraceAbstractionPreferenceInitializer.java` and `TAPreferences.java`: the int setting and its getter
  `kInductionLastStepCaseK()`. Keep CRLF.
- `parallel/kinduction/KInductionWorkerThread.java`: pass the schedule to the new constructor (one line, next to A's
  `mLiveLetters`).
- `parallel/invariants/InvariantSubscription.java`: the `stepCasesOver` flag and getter.
- `parallel/ParallelNwaCegarLoop.java`: the subscription list and the stop check (two small hooks).

### Verification

1. `mvn -o -q compile` in `Library-KInduction` and `TraceAbstraction`.
2. Copy `/home/max/Documents/GIT/ultimate-fork/uparalizer/releaseScripts/default/UAutomizer-linux` into the
   scratchpad. Patch it with `fast-rebuild.sh` for CoreRCP, Library-KInduction and TraceAbstraction, as A did.
3. Flags: parallel loop, 1 TA, 1 KI, value analysis off, A's shrink flag `true`, the new setting `3`. Time only on
   mains power.

| Program | Expect |
| --- | --- |
| `plans/kinduction-shrink-ts-examples/shrink.c` | TRUE, KI forward condition, clearly faster than A's ~100 s; "stopped the invariant supplier, every k-induction worker only does BMC" |
| `shrink-unsafe.c` | FALSE |
| `shrink-unsafe-deep.c` | FALSE by KI base case at k = 62 (A: same k), faster |
| same three, new setting `0` | identical to A (regression) |
| `shrink.c`, setting `3`, shrink off | TIMEOUT (E2's loop is unbounded): expected |
| `proc.c`, `proc-unsafe.c`, `rec.c` (`/tmp/claude-1000/s/701100985917/scratchpad/c/`), `--enable-assertions` | TRUE / FALSE / TRUE, no exceptions |

4. In each log, check which worker decided, the shrink lines, the BMC timing lines and the supplier stop.
5. `--validate` the TRUE witness of `shrink.c` and the FALSE witnesses. The FALSE witness of `shrink-unsafe-deep.c`
   exercises `readChains` on a mixed unrolling.
6. Append a "Result" section to `plans/kinduction-bmc-shrink.md` (files, table, open issues) and commit. Push
   (`git push -u origin kinduction-bmc-shrink`) only on the user's word.

## Result (2026-12-16)

### Files
- New in Library-KInduction: `BmcSchedule`, which holds the last k with a step case (0 = always) and the soundness
  argument for the mixed unrolling.
- Changed in Library-KInduction, all thin hooks on top of A:
  - `KInduction`:
    - a new constructor overload, to which A's constructor delegates with `BmcSchedule.never()`;
    - in the k loop, BMC skips the step case, asks the base case without reporting it to the supplier
      (`askBmcBase`), and logs the time of each query;
    - `startBmc` drops the injected invariants and calls `stepCasesOver()`;
    - in BMC, `shrink(k)` keeps the steps instead of retiring the query;
    - `readChains` reads each step with the restriction that step was built with.
  - `KInductionQuery`: records the disabled edges of each step it builds, read by `disabledEdgesOfBaseCaseStep(j, k)`.
  - `PcTransitionSystem`: `getDisabledEdges()` and a `getChainOfStep` overload with the disabled edges. The old
    overload delegates to it.
  - `IInvariantSupplier`: `default void stepCasesOver()`.
- Changed in TraceAbstraction:
  - `InvariantSubscription`: the flag and `areStepCasesOver()`. `InvariantSupplier` is unchanged.
  - `ParallelNwaCegarLoop`: `subscribeKInduction` and `stopInvariantSupplierAfterStepCases()`, checked at the top of
    every main iteration.
  - `KInductionWorkerThread`: passes the schedule.
  - `TAPreferences` and `TraceAbstractionPreferenceInitializer`: CRLF kept.
- CLI flag: `--traceabstraction.last.k.with.a.k-induction.step.case.in.parallel.trace.abstraction 3` (default 0 = off).

### Tests
- Setup:
  - Patched copies of uparalizer `UAutomizer-linux`: CoreRCP, Library-KInduction and TraceAbstraction, compiled in
    the reactor.
  - The default epf of this branch: 1 TA + 1 KI worker, value analysis off; 3 GB heap.
- **On battery, four runs at a time**: the times below only show the order of magnitude. Re-time them on mains power
  before comparing them with A.

| Program | Shrink / last step-case k | Result | Who decided / log |
| --- | --- | --- | --- |
| shrink.c | on / 3 | TRUE, 59 s | KI forward condition at k=111 on the mixed unrolling, 1.6 s after TA's refinement 6 (6 of 22 letters live; 38 s into the run, TA was slower than in A). Shrinks at k=14 (9 of 10 edges) and k=112 (5 of 10); supplier stopped at k≈14 |
| shrink.c | on / 0 (A) | TRUE, 48 s | KI, as in A: shrinks at k=12 and k=14, then decided |
| shrink.c | off / 3 | TIMEOUT (200 s) | BMC up to k=201, as expected (E2's loop is unbounded) |
| shrink-unsafe.c | on / 3 | FALSE, 23 s | KI base case SAT at k=12, before any shrink |
| shrink-unsafe.c | on / 0 | FALSE, 28 s | KI |
| shrink-unsafe-deep.c | on / 3 | FALSE, 27 s | KI base case SAT at k=62 after shrinks at k=19 and k=35; witness level FULL, 63 of 63 waypoint letters, so readChains read each step with its own restriction |
| shrink-unsafe-deep.c | on / 0 | FALSE, 24 s | KI |
| proc.c, `-ea` | on / 3 | TRUE, 30 s | TA; KI shrank 3 times in BMC |
| proc-unsafe.c, `-ea` | on / 3 | FALSE, 16 s | KI in BMC |
| rec.c, `-ea` | on / 3 | TRUE, 21 s | TA; KI shrank 2 times in BMC |
| shrink-unsafe-deep.c, `-ea` | on / 3 | FALSE, 22 s | KI in BMC after 2 shrinks |

- No exception and no assertion error.
- BMC queries stay cheap: at k≈110 on shrink.c, the base case takes 0.5–1 s and the forward condition 0.1–0.3 s.
  So no interrupt on a shrink is needed (point 4).
- `--validate`:
  - The FALSE witnesses of shrink-unsafe.c and shrink-unsafe-deep.c are confirmed.
  - The TRUE witness of shrink.c is Houdini on the whole system and holds only `0 <= 0`. The plain validator does not
    confirm it within 600 s, because it has to prove shrink.c alone, which neither TA nor KI can.
  - With A's shrink flag on in the validator, it is confirmed TRUE.

### Open issues
- The TRUE witness of a proof on a shrunk system is trivial for shrink.c (A's issue, unchanged).
- On shrink.c the time to the verdict is now TA's time to refinement 6. KI decides within about 2 s of it.
- Old steps stay in the solver for good in BMC. At k=200, 26k DAG nodes have been sent, and the queries still take
  under 3 s.
- A crashed KI worker never sets its flag, so the supplier then runs on, as it does today.

## Update (2026-12-18): per-edge shrinking from A

- Merged `kinduction-shrink-ts` (commit c320c08404, plan `plans/kinduction-shrink-ts-per-edge.md`).
- What changed in A:
  - The shrinker now drops an edge unless the refined abstraction has a path from its source's location to
    its target's location that passes no other edge end.
  - `ILiveLetters` became `ILiveAbstraction<STATE>`, and `LiveLetterPublisher` became
    `LiveAbstractionPublisher`.
- What changed here:
  - The `KInduction` overload with `BmcSchedule` takes `ILiveAbstraction<STATE>`.
  - `KInductionWorkerThread` passes the new subscription.
  - The javadoc of `BmcSchedule` links to `ILiveAbstraction`.
  - `shrink(k)` and the steps that remember their restriction (`readChains`) are unchanged.
- The letter counts in the table above are from the letter version.
- Tests: patched copies as before, shrink on, last step-case k = 3. Four or three runs ran at a time on mains
  power, so the times are rough. Witness validation was skipped (the user's choice).

| Program | Result | Log |
| --- | --- | --- |
| shrink.c | TRUE, ~40 s | KI forward condition unsat at k=91 on the mixed unrolling; shrinks at k=13 (9 of 10) and k=92 (5 of 10), keeping the steps; supplier stopped; "using the invariants of the k-induction proof at 2 loop head(s)" |
| shrink-unsafe.c | FALSE | KI base case sat at k=12, witness level FULL (13 of 13 waypoint letters) |
| shrink-unsafe-deep.c | FALSE | KI base case sat at k=62 after a shrink to 5 of 10 at k=34; witness level FULL, 63 of 63 waypoint letters |
| shrink-route.c | TRUE (TA) | 13 of 16 edges from version 1 on (letters: 16 of 16) |
| proc.c, `-ea` | TRUE | 7 of 8 edges |
| proc-unsafe.c, `-ea` | FALSE | KI base case sat at k=13 in BMC, witness level FULL |
| rec.c, `-ea` | TRUE | TA, before KI looked at an abstraction |

- No exceptions and no assertion errors.
