# k-induction on a shrinking transition system (branch `kinduction-shrink-ts`)

## Goal

In `ParallelNwaCegarLoop`, k-induction (KI) runs on a `PcTransitionSystem` built once from the **initial**
abstraction. TA keeps refining `A_{i+1} = A_i \ det(I_i)`, removing infeasible traces and then dead ends. Every
feasible error path stays in `A_i`. Therefore projecting `A_i` back onto CFG edges gives a sub-system of KI's
system that still contains every feasible error path. Concretely, keep only the letters still used by some
transition of `A_i`.

The goal: hand this shrinking projection to KI while it runs, without losing KI's progress.

Motivating example: TA proves assertion E2 unreachable. Dead-end removal then drops the whole region that only
leads to E2, including its loops. KI now only has to prove E1, so TA and KI together prove the program, which
neither does alone.

```c
int main() {
  int a = 0, b = 0;
  while (__VERIFIER_nondet_int()) { a += 2; b += 1; }
  if (a != 2*b) reach_error();            // E1: KI proves at k=1
  int i = 0, s = 0; int n = __VERIFIER_nondet_int();
  while (i < n) { s += i; i++; }
  if (s < 0) reach_error();               // E2: not k-inductive for KI; TA can prove it
}
```

Adjust the example so that, in the logs, KI alone really fails on E2 and TA alone is slow or diverges on E1.
Write an unsafe variant too.

## Design

1. **Main-thread side** (`TraceAbstraction/.../parallel/ParallelNwaCegarLoop.java`):
   - After each refinement, after `removeDeadEnds` in `computeAutomataDifference` (~1351) or after the
     abstraction is replaced, compute the set of live letters. These are the CFG edges that some internal, call
     or return transition of the new abstraction still uses.
   - Publish the set to the KI workers through a **new thread-safe class**, e.g. an `AtomicReference` holder with
     a version counter.
   - The KI worker's abstraction is a transferred copy, made in `KInductionWorkerThread.getAndTransferAbstraction`
     (~578) via `TransferBetweenMainAndWorker`. Find out whether its letters are the same objects or copies. If
     they are copies, build or keep a letter map from that transfer.
   - Log the number of live edges against the total per refinement.
2. **KI side** (`Library-KInduction/.../KInduction.java`, the k loop `kInduction()` ~358; encoding in
   `encoding/PcTransitionSystemFactory`, `LoopTreeFormulaBuilder`, `PcTransitionSystem`):
   - Between two k iterations, if the live set shrank, rebuild the transition system restricted to the live
     edges and **continue at the current k**.
   - **Keep the pc set fixed**: the original loop heads and waypoints, as pc values with the same meaning. Then
     every new step is a sub-step of an old step, so the base-case results ("no error path of ≤ k steps") carry
     over.
   - If heads disappeared and steps merged, the step count would change and the results would not carry over.
   - Preferred implementation: keep the original scope tree and cut graphs, and treat removed edges as `false`
     when rebuilding the step formula, so the loop analysis is not redone. If the code makes something else
     clearly better, document why in this file.
   - KI must get the live set through a hook, for example a new optional interface passed to the constructor,
     with `null` meaning off. Library-KInduction must not depend on TraceAbstraction.
3. **Soundness**:
   - Counterexamples found on the sub-system are real paths of the program.
   - Invariants that are inductive in the original system stay inductive in the sub-system, so the
     `InvariantSupplier` may keep using its original system. Do not change the supplier.
   - The forward condition on the sub-system is sound, because every error path is in it.
4. **Witnesses**: invariants proven on the sub-system need not hold on reachable states that cannot reach an
   error.
   - On a SAFE proof that used a shrunk system, re-check the witness invariants on the **original** system and
     drop the ones that fail. Use Houdini from INIT (`KInduction.houdini` ~1192; see
     `plans/kinduction-correctness-witnesses.md`).
   - Never report unchecked invariants.
   - Check `KInduction.computeWitnessInvariants` (~945) and `ParallelNwaCegarLoop.kInductionAnnotation` (~826).
5. **Setting**:
   - A boolean in `TraceAbstractionPreferenceInitializer`, e.g. label
     `Shrink k-induction transition system with the abstraction in Parallel Trace Abstraction`, **off by
     default**.
   - Thread it through `KInductionWorkerThread` / `setUpWorkerThread` (~995–1030).

## Rules (from `/home/max/Documents/GIT/ultimate-fork/ultimate/.claude/skills/ultimate-build-test/SKILL.md`, read it)

- **No budgets, timeouts or size caps "to be safe".**
- **Throw on unsupported cases.** Never swallow an exception.
- **New features go into new classes**; existing classes only get hooks.
- **Another session works in parallel** in `../ultimate-kinduction-abstraction-invariants` (branch
  `kinduction-abstraction-invariants`). It changes `InvariantSupplier`, `InvariantMessage` and the same
  `computeAutomataDifference` method of `ParallelNwaCegarLoop`. Keep your hooks there small to ease a later
  merge, and do not touch that worktree.

## Testing

- Compile: `mvn -o -q compile` in `trunk/source/Library-KInduction` and `trunk/source/TraceAbstraction`.
- Runnable tool:
  - Copy `/home/max/Documents/GIT/ultimate-fork/uparalizer/releaseScripts/default/UAutomizer-linux` (built
    2026-11-25) into your scratchpad.
  - Patch the copy with `/home/max/Documents/GIT/ultimate-fork/ultimate/.claude/skills/ultimate-build-test/scripts/fast-rebuild.sh <plugin-dir> <tool-copy>`
    for each plugin you changed **and** each plugin changed on this branch since 2026-11-25
    (`git log --since=2026-11-25 --name-only`).
- Run with `scripts/run-automizer.sh`. Use parallel settings with 1 TA worker and 1 k-induction worker; see the
  skill for the flags.
- Check in the log which worker decided.
- With the setting **on**: the example flips to TRUE and the unsafe variant stays FALSE.
- With the setting **off**: nothing changes.
- Validate the witness with `--validate`.
- Commit with a clear message and `git push -u origin kinduction-shrink-ts`.
- Finally, append a short "Result" section to this file: the files changed, the test outcomes and open issues.
  Commit and push it too.

# Appendix: exploration findings (TA ↔ k-induction wiring)

Abbreviations:
- `KI` = `trunk/source/Library-KInduction/src/de/uni_freiburg/informatik/ultimate/lib/kinduction`
- `TA` = `trunk/source/TraceAbstraction/src/de/uni_freiburg/informatik/ultimate/plugins/generator/traceabstraction`

## 1. k-induction and its transition system
- **`KI/KInduction.java`**
  - Class doc at 60–137 covers the three queries:
    - base case: `pc_0=INIT`, k steps, `pc_k=FINAL`;
    - step case: start anywhere except INIT, the first k states are error-free, the last state is an error;
    - forward condition: `pc_0=INIT`, k-1 steps without an error.
  - Constructors at 217/239 take an `INestedWordAutomaton` abstraction, an optional prebuilt encoding and an `IInvariantSupplier<CallNode<STATE>>`.
  - Methods: `buildTransitionSystem` 262, `run` 282, the k loop `kInduction()` 358, `answer`/`ask` 415/445, `collectInvariants` 806 (re-polls the supplier at every k), `computeWitnessInvariants` 945, `houdini` 1192.
  - Queries are assembled in `KI/KInductionQuery.java`.
- **`KI/encoding/PcTransitionSystemFactory.build`** (~75–95) has three stages:
  1. `ProcedureSummaries`:
     - a loop-free callee becomes one summary edge;
     - a callee with a loop is copied per call site;
     - recursion gets a stack pointer (`CallStack`).
  2. `LoopTreeFormulaBuilder`: recursive SCCs form a tree of `Scope`s, each with an acyclic cut graph.
  3. The tree becomes a `PcTransitionSystem`.

  The input is the NWA. Edges are the letters' `UnmodifiableTransFormula`s.
- **`KI/encoding/PcTransitionSystem.java`** (doc 68–112):
  - State = program variables plus `pc`.
  - `pc` values: `INIT=0` and `FINAL=1` (FINAL is the error and stutters), one per loop head (irreducible loops get one per entry), one per waypoint (a `break` target outside a loop).
  - One step goes from pc to pc through one scope's cut graph. It is a shared DAG formula `F(n) = OR(pc'=p ∧ outputs) ∨ OR_edges(e ∧ joins(e) ∧ F(m))`, with `step = OR_p (pc=p ∧ F(source))`.
  - SSA per step, with joins and liveness-based framing.
  - Nodes are `CallNode<STATE>` (`KI/encoding/CallNode.java`).
  - The counter sort is `Int`, or BV32 when the program is bit-precise (`CounterSort.java` ~40).
  - Accessors: `getHeadNodes` 960, `getWaypointNodes` 975, `getStepPairs` 990, `transfer` 619.
- **Parallel**: `TA/parallel/kinduction/KInductionWorkerThread.java`.
  - The constructor (~147) calls `getAndTransferAbstraction()` (578), which copies `mMainThread.getAbstraction()`.
  - The worker is created in `setUpWorkerThreads`, before any refinement, so it gets the **initial abstraction**: `ISLPredicate`s, one per CFG location.
  - `runKInduction` is at 232.
- **Sequential**: `TA/NwaCegarLoopWithKInduction.java` (doc 46–66).
  - It runs TA first, then the supplier, then KI.
  - KI may run on the **refined** abstraction: `runKInduction` 321–356, choice at ~336 `mKInductionOnInitialAbstraction ? mInitialAbstraction : mAbstraction`.

## 2. Orchestration (`TA/parallel/ParallelNwaCegarLoop.java`, created by `TA/CegarLoopFactory.java:237`)
- **Main loop**: `iterate`/`iterateWithWorkers`/`iterateMain` 269/294/313. The main thread finds counterexamples and refines; TA workers each check one counterexample.
- **`setUpWorkerThreads` (876)** creates:
  - an `InvariantSupplier` with its own executor and script, given the initial abstraction via `transferForInvariantSupplier` (~978);
  - N `CegarNwaWorkerThread`s;
  - M `KInductionWorkerThread`s, which never retire;
  - an optional value-analysis worker.
- **`setUpWorkerThread` (995)**: KI gets `mInvariantSupplier.subscribe(script)` (1026); TA workers get `invariantSink(...)` (1032).
- **Channels and transfer**:
  - queues: `mWorkerTaskQueue` (counterexamples) and `mWorkerResultQueue` (`VerdictQueue`);
  - `TransferBetweenMainAndWorker` copies automata, runs and terms;
  - `WorkerStateTransferrer` moves worker states into the main script.
- **Lifecycle**:
  - `handleWorkerResults` 379;
  - `releaseForKInduction` 708: when no TA worker is left, it drops the abstraction and stops the supplier;
  - `kInductionWorkerGone`/`stopInvariantSupplier` 675/690;
  - `dispatchLimit` 758;
  - `HeapWatchdog`, `RetirementTimer`.
- **Value analysis** (`TA/parallel/valueanalysis/ValueAnalysisWorkerThread.java`) can only refute. **Nothing submits `TrustedInvariants` today.**

## 3. Shared today
- **TA → supplier**: `CegarNwaWorkerThread.submitInterpolants()` (353–371), after an UNSAT trace check (338), sends one `InterpolantSequence(locations, interpolants)` per sequence.
  - Message types are in `TA/parallel/invariants/InvariantMessage.java`: `TrustedInvariants` (sound by construction, taken unchecked) and `InterpolantSequence`.
  - The channel is `IInvariantSink`.
- **`TA/parallel/invariants/InvariantSupplier.java`** (doc 77–107):
  - Candidates are interpolant conjuncts at loop heads and waypoints.
  - `InductivenessChecker` runs Houdini on the **same `PcTransitionSystem`**; KI hands it over via `IInvariantSupplier.systemBuilt`.
  - Proven invariants are published per `IcfgLocation` (`InvariantSubscription.getInvariant` 256, via `locationOf(CallNode.getState())`). Calling context is lost.
  - Other parts: a retry pool, probation (`InvariantProbation` can interrupt a slow KI query and give the answer itself), single-variable conjuncts only for nonlinear programs, and `takeTrusted` at 462.
- **The KI-side contract, `KI/IInvariantSupplier.java`**:
  - `getInvariant` (trusted, assumed at every unrolled state of that head);
  - `getWitnessCandidates`, `update`, `queryStarted`/`queryFinished`, `systemBuilt`/`systemFailed`;
  - `mayInterrupt`/`setInterrupter`/`takeAnswer`.
- **Not shared**: counterexamples do not go to KI. KI reports UNSAFE via `CegarLoopResultBuilder` (`reportWaypoints` 410 / `reportCounterexample` 562 in `KInductionWorkerThread`).
- **KI proof → main thread**: `WorkerThreadResult.kInductionSafe(...)`, then `useKInductionProof` (804) and `kInductionAnnotation` (826), which builds the witness on ICFG loop locations.

## 4. Refinement in TA
- **Sequential, `TA/NwaCegarLoop.java`**: `refineAbstraction` 302 → `enhanceInterpolantAutomaton` 331 (base in `TA/BasicCegarLoop.java:443`) → `computeAutomataDifference` 347 (`Difference` 364 / `DifferenceSenwa` 361 with `PowersetDeterminizer`, then minimization).
- **Parallel worker, `TA/parallel/CegarNwaWorkerThread.java`**:
  - `checkCounterexample` 314 → `refineAbstractionInternally` 534.
  - Enhancement at 665: `DeterministicInterpolantAutomaton` (predicate-abstraction modes, 716–724) or `NondeterministicInterpolantAutomaton` (eager modes, 705–712).
  - A local difference "for generalization" (565/585) only enhances the interpolant automaton.
- **Parallel main thread**:
  - `refinement` 1153 transfers the worker's subtrahend.
  - `enhanceInterpolantAutomaton` 1292 is a no-op.
  - `computeAutomataDifference` 1305 builds the `Difference`. With a proof it calls `mProofUpdater.updateOnIntersection(difference.getFst2snd2res(), ...)` (~1349), then `removeDeadEnds()` (~1351).
- **Abstraction states**, from `TA/PredicateFactoryRefinement.intersection` (81–118):
  - A product state is minuend × determinized subtrahend.
  - At a Hoare-annotation location it is `newSPredicate(pp, p1 ∧ p2)`. Otherwise it is `newDontCarePredicate(pp)`, so **the predicate is not stored**.
  - `IMLPredicate` follows the same pattern.
  - Workers use `computeProof=false` (~1007).
- **Determinized subtrahend states**: `PredicateFactoryForInterpolantAutomata.determinize` (83) builds the conjunction of the member predicates when `mPreserveTerms` is set, and DontCare otherwise.

## 5. Notes in `plans/`
- `kinduction-correctness-witnesses.md`:
  - Problem: witnesses are almost always empty (k=1 gives `true`; for k≥2, QE times out).
  - Plan: a fast path for k=1, a quantifier-free consecution check, Houdini before QE and as a fallback, enriching witnesses with supplier invariants, and partial annotations.
  - Its key point: once an annotation is proven inductive, any subset of it is valid.
- `two-ta-workers-bottlenecks.md`:
  - KI decides ~70% of tasks; TA workers slow it down 1.6–1.9×.
  - Causes: too many z3 processes, and a `dispatchLimit` bug.
  - Status: fixed by 8f2a5c0468 and bf88c55800.
- `transfer-nontheory-consts.md`: `transferTransformula` copied non-theory constants (`#funAddr~…`) unchanged. The fix is `transferConsts` via `ProgramVariableTransferrer`.

## Result (2026-12-11, commit 8faa8a08fe)

### Files
- New in Library-KInduction:
  - `ILiveLetters`: the hook, a versioned set of live letters; `null` turns shrinking off.
  - `TransitionSystemShrinker`: an edge is dropped when its target state is no longer reachable from its source state over live letters. Calls and returns count as plain edges, which over-approximates and is sound. Dropped edges stay dropped.
- Changed in Library-KInduction:
  - `PcTransitionSystem`: `restrictTo(BitSet)`, `getEdgeSource/Target`, `getNumDisabledEdges`.
    - Disabled edges are `false` only in the query steps and in `getChainOfStep`.
    - The full-frame step and `composeSteps` keep every edge.
    - The pc values and cut graphs are unchanged; the system is restricted, not rebuilt.
  - `KInductionQuery`: guard suffix, `retire()`.
  - `KInduction`:
    - New constructor parameter.
    - `shrink(k)` at the top of each k: retire the query, then start a new one on the same solver.
    - Witness: invariants are checked on the whole system, and the k=1 shortcut is skipped once the system has shrunk.
- New in TraceAbstraction: `LiveLetterPublisher`.
  - Maps main-thread letters to each KI worker's letters via `TransferBetweenMainAndWorker.getTransferredLetter`.
  - Logs `Main: x of y letter(s) live after refinement i`.
  - Stops for good after the first non-INTERPOLANT refinement.
- Changed in TraceAbstraction:
  - The hook in `ParallelNwaCegarLoop` sits in `refinement()` after minimization, not in `computeAutomataDifference`, to keep the merge with kinduction-abstraction-invariants easy.
  - `KInductionWorkerThread`, `TransferBetweenMainAndWorker`, `TAPreferences` and `TraceAbstractionPreferenceInitializer` get small hooks only.
  - CLI flag: `--traceabstraction.shrink.k-induction.transition.system.with.the.abstraction.in.parallel.trace.abstraction true`.
- `InvariantSupplier`, `InvariantMessage` and `computeAutomataDifference` are unchanged.

### Examples (`plans/kinduction-shrink-ts-examples/`)
- `shrink.c`:
  - E1: a hash loop bounded by n ≤ 10. It is not k-inductive and needs k ≈ 12 for the forward condition.
  - E2: `t` counts up or down by `f`. KI cannot prove it; TA proves it after a few refinements.
- `shrink-unsafe.c`: E1 is reachable at n = 10.
- `shrink-unsafe-deep.c`: E1 is reachable only after 60 iterations, so KI finds it after shrinking.

### Tests
- Setup: patched copies of uparalizer `UAutomizer-linux`, not a fresh build.
  - Patched plugins: CoreRCP, Library-KInduction and TraceAbstraction, compiled in the reactor.
  - Default epf of this branch: 1 TA + 1 KI worker, 3 GB heap, 180 s.

| Program | Setting | Result | Who decided / log |
| --- | --- | --- | --- |
| shrink.c | TA alone | TIMEOUT | 8 iterations |
| shrink.c | KI alone | TIMEOUT | k = 149, step case sat |
| shrink.c | off (patched and unpatched) | TIMEOUT | — |
| shrink.c | on | TRUE (~100 s) | KI: 15 → 6 of 22 letters live; k=12: 9 of 10 edges, k=18: 5 of 10; forward condition unsat at k=17; "Main: using the invariants of the k-induction proof" |
| shrink-unsafe.c | on / off | FALSE / FALSE | KI base case sat at k=12 in both, before any shrink |
| shrink-unsafe-deep.c | on | FALSE | KI base case sat at k=62 after shrinking to 5 of 10 edges |
| shrink-unsafe-deep.c | off | FALSE | TA |

- `--validate`:
  - The TRUE witness of `shrink.c` (on) is confirmed TRUE. It is a Houdini result on the whole system and has only one non-trivial invariant.
  - The FALSE witnesses of `shrink-unsafe.c` and `shrink-unsafe-deep.c` (on) are confirmed FALSE.
- Extra runs with `--enable-assertions` and the setting on:
  - `proc.c` (summarized and unfolded procedures, error in a callee): TRUE, shrunk 3 times.
  - `rec.c` (recursion): TRUE, shrunk 2 times.
  - `proc-unsafe.c`: FALSE.
  - No exceptions in these runs.

### Open issues
- In the safe example, the shrink comes late: TA's refinement 6 removes E2's region at about 22 s. KI then needs most of the remaining time, because each k on the shrunk system goes through the invariant supplier's probation (the "aborted the STEP case" lines).
- The witness of a shrunk proof is usually weaker than the proof, because Houdini runs on the whole system. This is sound, but often trivial.
- Steps of a retired query stay in the solver behind a guard that is asserted false. They are not deleted.
- Not benchmarked on SV-COMP yet.
