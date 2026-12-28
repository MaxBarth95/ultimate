# k-induction shrinking: per-edge reachability in the refined abstraction

## Context

Today the main thread publishes only the **set of live letters** of the refined abstraction A
(`LiveLetterPublisher`). `TransitionSystemShrinker.update()` keeps an edge (s,t) of the
`PcTransitionSystem` if t is reachable from s over live transitions of the worker's automaton, **along any
route**. This loses precision in two ways:

1. **Projection.** States of A are reduced to letters. A path the refinement excluded survives as long as
   each of its letters is still used somewhere in A.
2. **Route.** The search may go through other graph nodes, such as another loop head. An edge whose own
   paths are dead is kept if its target can be reached another way. Example: `h -(assume c)-> i2` survives
   through `h -(!c)-> i1 -> i2`.

Goal (the user's choice): decide each edge from **A's own states and transitions**, and only along the
edge's **own region**. The `restrictTo` mechanism, the same-k carry-over, the witness handling and the
ERROR/UNKNOWN stop rule stay unchanged. Limits, by design:
- A formula edge stays all-or-nothing. A union, such as both branches of an `if` between the same two
  nodes, keeps its whole formula as long as one way through it is alive.
- Exclusions that span several steps are not captured. That would need a monitor variable, which the
  user decided against.

## Design

**Why it is sound.** A formula edge (s,t) stands for paths from s to t whose inner states are not graph
nodes:
- composed chains and unions from `ProcedureSummaries.reduce`, whose inner states are removed from the graph;
- summary edges through a loop-free callee, whose states are not nodes;
- direct letters.

Every feasible error path stays in A, because refinement uses interpolant automata only and dead-end
removal is done before the publish (`ParallelNwaCegarLoop.computeAutomataDifference`, `removeDeadEnds`).
So for each edge on such a path, A has a run from a state at loc(s) to a state at loc(t) that does not
pass through any other node location.

**The check.** For each source s of an enabled edge:
1. Run one multi-source BFS in A. Start from the successors of all A-states at loc(s).
2. Expand only A-states at non-node locations. Record the node locations that are hit.
3. Disable edge (s,t) if loc(t) was not hit.

Calls and returns count as plain edges, as today; this over-approximates and is sound. The search stays
inside one edge's region, so it is cheaper than today's unbounded search.

**Mapping states to locations.** A's states and the worker's states are `ISLPredicate`s. The transfer
shares the worker's states with the main thread (`KInductionWorkerThread.java:303`), so their
`getProgramPoint()` objects are identical.
- A location blocks the search only if **every** worker state at it is a node. This stays sound if the
  worker started on an already refined abstraction, which has several states per location.
- A state without a single program point throws `UnsupportedOperationException` at subscription. Check
  that this retires only the k-induction worker; `KInductionWorkerThread.java:225` treats
  `UnsupportedOperationException` as expected.

**The snapshot.** After each interpolant refinement, the main thread builds an immutable snapshot of A:
- states numbered 0..n-1;
- `int[][]` successors, with internal, call and return transitions all as plain edges;
- `int[]` location id per state;
- location → state ids.

It never shares A itself, because a later dead-end removal could mutate it while a worker reads it. Each
refinement gets a new version; the "same size" shortcut goes away. The BFS runs on the worker thread, and
skipped versions cost nothing.

This **replaces** the letter version. A path in A uses only live letters, so the new check is at least as
precise and needs no new setting. The setting name and CLI flag stay.

## Changes

Library-KInduction (`trunk/source/Library-KInduction/src/.../lib/kinduction/`):
- `ILiveLetters.java` → `git mv` to **`ILiveAbstraction.java`** (`ILiveAbstraction<STATE>`):
  - `LiveAbstraction<STATE> latest()`, where `LiveAbstraction` has `int version()` and
    `Set<STATE> reachedNodes(STATE source, Set<STATE> nodes)`.
  - Contract: at least every node that a feasible error path reaches from `source` without another node
    in between. Thread-safe, never waits.
- `TransitionSystemShrinker.java`:
  - Drop `LETTER`, `mAbstraction` and `liveSuccessors`/`reachableFrom`.
  - Compute `nodes` once from all `getEdgeSource`/`getEdgeTarget`.
  - Group the enabled edges by source and call `reachedNodes` once per source.
  - Keep: the version check, the monotone `mDisabled`, `restrictTo`, and the log line (add: the number of
    sources searched).
  - Rewrite the class javadoc for the region argument above.
- `KInduction.java`: the constructor parameter becomes `ILiveAbstraction<STATE>`, plus the shrinker
  construction and the "Shrinking" paragraph of the class javadoc. `shrink(k)` is unchanged.

TraceAbstraction (`trunk/source/TraceAbstraction/src/.../traceabstraction/parallel/`):
- `kinduction/LiveLetterPublisher.java` → `git mv` to **`LiveAbstractionPublisher.java`**:
  - `publish(A, type, refinement)`: same stop rule; build the snapshot and log the number of states,
    transitions and ms.
  - `subscribe(Set<IPredicate> workerStates)`: map each worker state to its location. A subscription
    implements `reachedNodes` as the BFS above on its latest snapshot (`AtomicReference`).
- `kinduction/KInductionWorkerThread.java`: subscribe with `mAbstraction.getStates()`. The letter mapping
  is no longer needed.
- `ParallelNwaCegarLoop.java`: type and name change only. Do not touch `computeAutomataDifference`;
  another session edits it.
- `TransferBetweenMainAndWorker.java`: remove `getTransferredLetter`, which only this branch added and no
  longer uses.
- `preferences/TraceAbstractionPreferenceInitializer.java`: update the description text of the setting.

## Verification

Follow `plans/kinduction-shrink-ts.md` § Testing (the ultimate-build-test skill).
1. `mvn -o -q compile` in Library-KInduction and TraceAbstraction.
2. Patch a scratchpad copy of uparalizer `UAutomizer-linux` with `fast-rebuild.sh` for CoreRCP,
   Library-KInduction and TraceAbstraction. Use 1 TA + 1 KI worker and the setting on.
3. Run `plans/kinduction-shrink-ts-examples/{shrink,shrink-unsafe,shrink-unsafe-deep}.c`. Expect the
   verdicts in the Result table of `plans/kinduction-shrink-ts.md` (TRUE / FALSE / FALSE). Compare the
   "leave X of Y edge(s)" lines against the HEAD build: X must be ≤ the old value at the same version.
4. Add a new example, `plans/kinduction-shrink-ts-examples/shrink-route.c`: outer loop h; `if (x < 0) {}`
   else `{ while (*) {} }` (inner head i1); then the inner loop i2 with the error. x only grows, so
   `assume x<0` dies. Expect the new build to drop `h → i2` while the HEAD build keeps it (via i1).
5. Setting off: unchanged results. `--validate` the TRUE and FALSE witnesses.
6. With `--enable-assertions`: procedure and recursion examples (summarized, unfolded and recursive
   callees), with no exceptions.

## Then: the same on `kinduction-bmc-shrink`

Branch C (worktree `../ultimate-kinduction-bmc-shrink`, commit 41ffa7512d) is stacked on this branch. It
reuses `ILiveLetters`, `TransitionSystemShrinker`, `restrictTo` and `LiveLetterPublisher` unchanged, and
only adds a `KInduction` overload with `BmcSchedule` and a `mLiveLetters` field. It does not touch
`computeAutomataDifference`.

1. After the change above is committed on `kinduction-shrink-ts`, **merge** `kinduction-shrink-ts` into
   `kinduction-bmc-shrink` in its worktree. A merge, not a rebase: C is already pushed, so no force-push.
   Leave its untracked `releaseScripts/default/UDebugUI-*` alone.
2. Resolve the conflicts and follow the new types:
   - The `KInduction` overload with `BmcSchedule` takes `ILiveAbstraction<STATE>`, and so does its javadoc
     `{@link}` to the other constructor.
   - In C's `shrink(k)`, the BMC branch (steps kept, dead edges left out of new steps only) and the k-induction
     branch (retire plus a new query) stay as they are. Only the source of `update()` changes.
   - `KInductionWorkerThread` passes the new subscription together with `new BmcSchedule(...)`.
3. Soundness is unchanged. Every feasible error path is still a path of each restricted step, so the mixed
   unrolling's base case and forward condition stay sound and complete. The per-step remembered
   restrictions used for waypoints (`readChains`) need no change.
4. Verify as in `plans/kinduction-bmc-shrink.md` § Verification, with the last-step-case-k setting set to 3:
   - `shrink.c` → TRUE, `shrink-unsafe.c` → FALSE, and `shrink-unsafe-deep.c` → FALSE with witness level
     FULL (every waypoint letter read from its own step).
   - `shrink-route.c` from above.
   - Compare the "leave X of Y edge(s)" lines and the k of the first shrink against the Result table there.
   - `--validate` the witnesses.
5. Update the wording "live letters" in `plans/kinduction-bmc-shrink.md` (Context and Result), and append a
   short note on the result to its Result section. Commit with a merge commit plus one follow-up commit if
   needed. Push only on the user's word.

## Wrap-up

- Copy this plan to `plans/kinduction-shrink-ts-per-edge.md`, commit it, and append a "Result" section
  to it: changed files, the edge counts old vs. new, verdicts, and open issues.
- Commit the code with a plain subject (not "Optimization"). Push only on the user's word, after the runs
  pass.

## Result (2026-12-18)

### Files
- `ILiveLetters` → `ILiveAbstraction<STATE>`: `latest()` returns a `LiveAbstraction` with `version()` and
  `reachedNodes(source, nodes)`.
- `TransitionSystemShrinker<STATE>`:
  - computes the nodes once (the ends of all formula edges);
  - asks `reachedNodes` once per source of an enabled edge;
  - disables an edge whose target was not reached.
- `KInduction`: constructor parameter and javadoc only.
- `LiveLetterPublisher` → `LiveAbstractionPublisher`:
  - the main thread publishes an immutable snapshot (states plus `int[][]` successors over transitions of
    every kind) after each interpolant refinement;
  - the k-induction thread looks up the locations on its first question, so a state without a single
    location throws `UnsupportedOperationException` there and retires only that worker;
  - the BFS starts at the A-states at the source's location and passes only locations where not every
    worker state is a node.
- `KInductionWorkerThread` subscribes with `mAbstraction.getStates()`.
- `TransferBetweenMainAndWorker.getTransferredLetter` is removed; the file now equals the base branch again.
- The setting's description text is updated.
- New example: `plans/kinduction-shrink-ts-examples/shrink-route.c`.

### Tests
- Setup:
  - Patched scratch copies of uparalizer `UAutomizer-linux`: CoreRCP, Library-KInduction and
    TraceAbstraction were compiled in the reactor, and the epf files were taken from this branch.
  - "old" = HEAD a8bfe2baba (letters), "new" = this change.
  - Default epf: 1 TA + 1 KI worker. Setting on unless stated otherwise.
- Witness validation was skipped (the user's choice).

| Program | Old | New |
| --- | --- | --- |
| shrink.c | TRUE; v1: 9 of 10 edges (k=12), v2: 5 of 10 (k=16) | TRUE; v3: 9 of 10 (k=13), v6: 5 of 10 (k=18); "k-induction proof without invariants" in both |
| shrink-route.c | TRUE (TA); 16 of 16 edges at every version | TRUE (TA); 13 of 16 edges from v1 on |
| shrink-unsafe.c | – | FALSE, KI base case sat at k=12 after a shrink to 9 of 10 |
| shrink-unsafe-deep.c | FALSE, KI base case sat at k=62; shrinks 9/10 (k=13), 5/10 (k=31) | FALSE, KI base case sat at k=62; shrinks 9/10 (k=13), 5/10 (k=30) |
| shrink.c, setting off | – | TIMEOUT (300 s), no shrink |
| proc.c (`-ea`, summarized + unfolded callee) | – | TRUE, 7 of 8 edges |
| proc-unsafe.c (`-ea`) | – | FALSE, KI base case sat at k=13 after a shrink |
| rec.c (`-ea`, recursion) | – | TRUE, 11 of 11 edges |

- Every new edge count is ≤ the old one at the same abstraction.
- No exceptions besides the usual shutdown messages.
- Shrinking takes 0–2 ms per version on these examples, and publishing takes ≤ 38 ms.
- The proc/rec inputs are scratch files, not committed.

### Open issues
- In `shrink.c` the first shrink came later than with letters (k=13 vs. 12). This is the timing of when
  KI sits between two values of k, not the check itself.
- A union edge (both branches of an `if` between the same nodes) is still all-or-nothing.
- Exclusions that span several steps are not captured (that would need a monitor, which was decided against).
- Not benchmarked on SV-COMP yet.
