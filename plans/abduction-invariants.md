# Plan: abductive strengthening for the InvariantSupplier (branch `abduction`)

## Context

The invariant supplier thread of the parallel CEGAR loop
(`TraceAbstraction/.../parallel/invariants/InvariantSupplier.java`) only filters candidates; it generates none of its own.
Every candidate is a conjunct of a TA interpolant at a loop head or waypoint. `InductivenessChecker` runs Houdini on
k-induction's `PcTransitionSystem` and keeps the largest mutually inductive subset. A dropped candidate just waits in a
FIFO retry pool (1000 entries). Nothing strengthens a dropped candidate, nothing is aimed at the property (pc = FINAL),
and nothing weakens a candidate that is too strong (e.g. `a = b` where only `a <= b` holds).

### What the literature says
- **HOLA**: Dillig, Dillig, Li, McMillan, OOPSLA'13. Invariants start at `true` and are only strengthened. For a failing
  VC clause `χ ∧ φ ⇒ γ` it abduces ψ with `χ ∧ ψ ⊨ γ` and `SAT(χ ∧ ψ)`. ψ is computed as
  `simplify(QE(∀V. χ⇒γ), χ)`, where V is a maximum universal subset (the complement of a minimum satisfying assignment,
  CAV'12). Abducts are enumerated strongest first by adding ¬ψ to the context. A wrong guess is undone by DFS
  backtracking. HOLA itself has **no Houdini step**.
- **Expresso**: Ferles, Dillig et al., PLDI'18. Abduction plus Houdini: `abduce(P, wp(s,Q))` produces candidates and
  a Houdini fixpoint prunes them.
- **Our combination**: Houdini replaces HOLA's backtracking. When Houdini drops a candidate, or a node can step into
  FINAL, we abduce a few alternative strengthenings at the predecessor pc nodes. They are offered to Houdini together
  with the dropped candidate, and Houdini keeps whatever turns out mutually inductive. Abducts of abducts are bounded
  by a depth limit, which plays the role of HOLA's cap on strengthenings.

### Reusable code that already exists
- `Library-SmtLibUtils/.../smtlibutils/abduction/Abducer.java`: ∀-QE, then `MaximumUniversalSetComputation` (Dillig
  MSA/MUS branch and bound), then `SmtUtils.simplify(…, context, SIMPLIFY_DDA)`. It returns one abduct.
- `MaximumUniversalSetComputation(services, mgdScript, phi, context, cost)`: exponential in the number of free variables.
- `PartialQuantifierElimination.eliminate`, `QuantifierUtils.isQuantifierFree`, `CommuhashNormalFormTransformer`. The
  existing QE-with-timeout pattern is in `KInduction.strengthenWithNoErrorWithinK` / `eliminateNoErrorWithinK`
  (`Library-KInduction/.../KInduction.java:1094-1170`).
- `PcTransitionSystem.composeSteps` (`.../kinduction/encoding/PcTransitionSystem.java:1168`) composes, for each pc pair,
  one `UnmodifiableTransFormula` with `PathFormulaComposer.pathsBetween` + `LoopTreeFormulaBuilder.combineAlternatives`.
  That is the QE-friendly per-pair relation abduction needs. Today the result is private: it is a `ComposedStep` list
  hidden behind a `BiFunction`.
- Template for building an abduction problem from TransFormulas:
  `Library-TraceCheckerUtils/.../independence/SemanticIndependenceConditionGenerator.java:142-178`. Worked examples:
  `Library-ModelCheckerUtilsTest/.../smt/AbductionTest.java` (`transformulaPre`).

## Decision 2026-12-03: no budgets or time limits beyond the algorithm's

Runs happen in the cloud under benchexec, which enforces the global time and memory limit. So the only bound in the
implementation is the one the algorithm needs to terminate: the **depth** of abducts of abducts (3). Everything else
that this plan first listed is gone:
- per-abduction timeout and its preference;
- per-call query budget and wall-clock deadline;
- `MAX_STRENGTHENING_ROUNDS`, `MAX_ALTERNATIVES` (every abduct is enumerated);
- the variable cap of the MUS;
- the DAG-size filter;
- the caps on remembered guesses.

Termination is by construction instead: every abduction is done at most once per key, which is
(candidate, guess, source, target) or (guess, source) for FINAL. The enumeration of abducts ends because each one has
its own universal subset. Where the sections below still mention such limits, this decision wins.

## Branch setup

```
cd /home/max/Documents/GIT/ultimate-fork/ultimate          # main repo (worktrees share it)
git worktree add ../ultimate-abduction -b abduction uparalizer   # uparalizer == origin/uparalizer == 37ab9c64f0
```
All work happens in `/home/max/Documents/GIT/ultimate-fork/ultimate-abduction`. The `uparalizer` worktree is left
untouched, including its uncommitted files.

## Design: three new features, each in its own new class

The abduction query, uniform for all goals. Let `n` be a pc node, `goal` a candidate `c` at a node `m` (or `false` for
FINAL), `T = T(n→m)` the composed step over pre-state TermVariables `x` (`pv.getTermVariable()`), post-state fresh TVs
`x'` and aux vars `a`, and `K_n` the known invariants plus current candidates at `loc(n)`.

```
premise    = K_n(x)
conclusion = T(x, x', a) ⇒ goal(x')        // goal(x') = c with assigned vars renamed to their out TVs; false for FINAL
forbidden  = x' ∪ a                        // eliminated by ∀; ψ is over x only, i.e. a candidate at loc(n)
ψ: K_n ∧ ψ ⊨ (T ⇒ goal'),  SAT(K_n ∧ ψ)
```
### Initial guess: the interpolant sequence, not `true`
HOLA starts every loop invariant at `true` and abduces everything else. We start each search from the TA interpolant
sequence instead, because it is already a proof of one infeasible trace:
- **Δ₀ = the sequence.** For a sequence, `Δ₀(loc_i) := interpolant_i` at every head and waypoint. Houdini first checks
  its conjuncts (as today). Abduction only strengthens what Houdini dropped: `Δ(loc) := Δ(loc) ∧ ψ`.
- **The sequence is the abduction context.** In the query below, `K_n` is not just `known(loc(n))`. It is
  `known(loc(n)) ∧ I_seq(loc(n))`, the interpolant of *the same sequence* at the predecessor's location. Because
  `SAT(K_n ∧ ψ)` is required and ψ is simplified against `K_n`, abducts never contradict the trace proof, and
  `SIMPLIFY_DDA` strips what the interpolant already says. The goal is the dropped conjunct of that same sequence.
- **Bookkeeping**: new record `InterpolantGuess(Map<IcfgLocation, Term> interpolantAt, int sequenceId)`.
  `InvariantSupplier.takeCandidates` builds it, from the already transferred terms of the message, before splitting
  into conjuncts. `CandidateStrengthener` remembers, per `(location, conjunct)`, the guess or guesses it came from;
  abducts inherit their parent's guess. A conjunct from several sequences is repaired once per guess (bounded by
  `MAX_GUESSES_PER_CANDIDATE`, e.g. 2, newest first).
- **Safety goals start from the sequence too**: abduction with goal `false` at a node `n` that steps into FINAL uses
  `known ∧ I_seq(loc(n))` of the sequences that reach `loc(n)`. Only if no sequence covers `loc(n)` does it fall back
  to `known` alone (HOLA's `true` start).
- **Soundness is unchanged**: the interpolant serves only as context for abduction and is never assumed in a Houdini
  query. Every abduct is still just a candidate that Houdini must prove together with the rest.

Pairs with `n = INIT` are not abduced: INIT has no precondition, so an abduct there cannot hold. Instead they serve as a
cheap initiation filter. If `T(INIT→m) ⇒ c'` is not valid, `c` can never become an invariant, so nothing is abduced
for it (the counterpart of HOLA's `⊭ χ` backtrack).

### 1. `PcStepComposer` (new, `Library-KInduction/.../kinduction/encoding/`)
- Lazily composes and caches `UnmodifiableTransFormula between(int fromPc, int toPc)`. Returns `null` if no path exists.
- Also offers `Set<Integer> predecessors(int toPc)`, built from `getStepPairs()`.
- Holds the `edges` / `nodesOfTarget` maps and the `PathFormulaComposer` that `composeSteps` builds today.
- `PcTransitionSystem` gets `public PcStepComposer stepComposer(services, logger, mgdScript)`. The `composeSteps` body
  is refactored to iterate `stepComposer(...).between(...)` over all pairs, with no change in behaviour. That keeps
  `DagNode` and the other internals private: the composer gets the plain maps it needs from the factory method.
- Must be called while the script is unlocked, as `composeSteps` requires today.

### 2. `AbductEnumerator` (new, `Library-SmtLibUtils/.../smtlibutils/abduction/`)
- `List<Term> enumerate(Term premise, Term conclusion, Set<TermVariable> forbidden, int max)`, strongest abduct first,
  following HOLA Fig. 4:
  - φ := ∀forbidden. (premise ⇒ conclusion), by `PartialQuantifierElimination.eliminate` on commuhash normal form;
  - stop if φ is not quantifier-free, or `premise ∧ φ` is not SAT;
  - repeat up to `max` times: run `MaximumUniversalSetComputation(φ, context = premise ∧ ¬ψ_1 ∧ … )`, then
    `SmtUtils.simplify(…, premise, SIMPLIFY_DDA)`.
- **Variable cap** (constant, e.g. 10 free variables): above it, skip the MUS and return only `simplify(φ, premise)`, to
  avoid the exponential branch and bound.
- Leaves `Abducer` unchanged (its users keep their behaviour). It reuses the same building blocks and keeps the
  `checkResult`-style sanity check in an `assert`.

### 3. `TransitionAbducer` (new, `TraceAbstraction/.../parallel/invariants/`)
Builds and solves the abduction query above for one `(n, m, goal)` on the supplier's script.
- Renames, like `PcTransitionSystem.composedStep`:
  - in-vars → `pv.getTermVariable()`;
  - out-vars of assigned vars → fresh TVs (`mgdScript.constructFreshTermVariable`);
  - aux vars stay as they are and are forbidden;
  - old vars → `pv.getDefaultConstant()`.
- Substitutes the goal with `PureSubstitution`.
- Theory guard: abduces only if every variable involved has sort Int or Real. Bitvector/float goals are skipped,
  because Ultimate's QE is weak there and would only burn time.
- Runs each abduction under a child timer, following the `registerChildTimer` pattern in
  `KInduction.strengthenWithNoErrorWithinK`. A `ToolchainCanceledException` from that child timer counts as "no
  abduct" rather than stopping the supplier.
- Filters the results:
  - quantifier-free;
  - `InductivenessChecker.isExpressible`;
  - neither `true` nor `false`;
  - DAG size under a bound;
  - each conjunct not already known or tried at `loc(n)`.

### 4. `CandidateStrengthener` (new, `TraceAbstraction/.../parallel/invariants/`): the orchestrator
Called by the supplier, owns the budgets and the memo tables, and keeps statistics for the log.
- `void addGuess(InterpolantGuess guess, Map<IcfgLocation, Set<Term>> conjuncts)`: called from `takeCandidates`.
- `Map<IcfgLocation, Set<Term>> repair(Map<IcfgLocation, Set<Term>> rejected, Map<IcfgLocation, Set<Term>> known)`,
  with premise `known ∧ I_seq` per the section on the initial guess:
  - for each rejected `c` at `l`, take every pc node `m` of `l` and every predecessor `n` of `m` (`n ∉ {INIT, FINAL}`)
    after the initiation filter;
  - compute up to `MAX_ALTERNATIVES` (2) abducts at `loc(n)`;
  - return the abducts **together with `c`**, so the next Houdini round checks them mutually;
  - each abduct gets `depth = depth(c) + 1`, and nothing is abduced beyond `MAX_DEPTH` (3);
  - each `(c, l)` is repaired at most once per change of `known`.
- `Map<IcfgLocation, Set<Term>> safetyGoals(known)` (property-directed): for every `n` with a step pair `(n, FINAL)`,
  abduce with goal `false`. The abducts get depth 0, and Houdini rejections are repaired like any other candidate.
  This recomputes whenever `known` changed (memoised per node and known version).
- `Map<IcfgLocation, Set<Term>> splitEqualities(rejected)`: equality splitting, with no QE. A rejected `a = b` over
  Int/Real becomes `a <= b` and `a >= b` at the same location, once per candidate. The decomposition helper is a small
  new class `EqualitySplitter` (using `SmtUtils.leq`/`geq`), so `CandidateStrengthener` only orchestrates.
- **Budget**: at most `MAX_ABDUCTIONS_PER_ROUND` (e.g. 20) queries and the per-abduction timeout from the settings.
  Repair goes first (it is cheaper and targeted), then safety.
- Created lazily on the first `getChecker()`, so it shares the checker's `PcTransitionSystem` and constants. It reads
  node↔location through two small new package-private accessors on `InductivenessChecker`:
  `Set<Integer> nodesOf(IcfgLocation)` and `IcfgLocation locationOf(int node)`.

### 5. Minimal changes in existing classes
- **`InvariantSupplier.process()`** (`:385-440`): the round loop changes from "stop if nothing new was proven" to:
  ```
  rejected := checkAndRemember(round, changed)   // now also fills a rejected map (they still go to the retry pool)
  next := strengthener == null ? {} : strengthener.splitEqualities(rejected) ∪ strengthener.repair(rejected, known())
          ∪ (mKnownGrew or first round ? strengthener.safetyGoals(known()) : {})
  if newlyProven == 0 && next is empty → break;  round := next (plus the retry pool when known grew, as today)
  ```
  An outer cap `MAX_STRENGTHENING_ROUNDS` per `process()` call makes sure it ends.
  - New constructor parameter `AbductionSettings abduction` (a record next to `Probation`; `null` = off), with fields
    `perQueryTimeoutMillis`, `maxDepth`, `maxAlternatives`.
  - Skips abduction when `mNonlinear`.
- **`run()`**: if abduction is on, call `process(List.of())` once the transition system exists (a non-blocking check
  of `mBuiltSystem.isDone()` in the poll loop). Safety goals then do not have to wait for the first interpolant. With
  probation off, the loop's `take()` becomes a `poll` with `WATCH_INTERVAL_MILLIS` until that seeding has happened.
- **`InductivenessChecker`**: only the two accessors above. Houdini itself stays unchanged.
- **Preferences** (`TraceAbstractionPreferenceInitializer` near `:610`, `TAPreferences` near `:745`):
  - `LABEL_INVARIANT_ABDUCTION` = "Abductive strengthening of invariant candidates", boolean, **default true**;
  - `LABEL_ABDUCTION_TIMEOUT` = "Timeout per abduction of invariant candidates (ms)", default 2000.
- **Wiring**: `ParallelNwaCegarLoop.setUpWorkerThreads` (`:880-904`) gets `abductionSettings()` (null if off), as
  `probationSettings()` does. Same for `NwaCegarLoopWithKInduction.synthesizeInvariants` (`:382-430`), so the sequential
  mode benefits too.
- **Default settings**: add `Abductive\ strengthening\ of\ invariant\ candidates=true` to the 8
  `trunk/examples/settings/default/automizer/svcomp-{Reach,Overflow}-{32,64}bit-Automizer_{Default,Bitvector}.epf`,
  next to the value-analysis line. Explicit, like commit 37ab9c64f0; the Bitvector configs are harmless because of the
  theory guard.

### Commit order (one topic per commit, message style like the branch history)
1. `PcStepComposer` + `composeSteps` refactor (no behaviour change).
2. `AbductEnumerator` + unit tests.
3. `InterpolantGuess` + `EqualitySplitter` + repair (starting from the interpolant sequence) via `TransitionAbducer` / `CandidateStrengthener` + supplier loop.
4. Safety goals (property-directed) + seeding in `run()`.
5. Preferences, wiring, default settings.

## Verification
- **Unit tests**:
  - `Library-ModelCheckerUtilsTest/.../smt/AbductEnumeratorTest.java`, modelled on `AbductionTest`: the `transformulaPre`
    case; the HOLA example `x ≥ n ⇒ y ≥ n` with forbidden `{n}`, which must yield `y ≥ x`; enumeration gives distinct
    abducts; the variable cap.
  - `Library-KInductionTest`: `PcStepComposer.between` composed over all pairs equals what `composeSteps` gives today
    (compare via `SmtUtils.checkEquivalence`).
- **Build**: the usual Maven/Tycho build of the touched plugins (TraceAbstraction, Library-KInduction,
  Library-SmtLibUtils).
- **End-to-end**:
  - Run `UAutomizer` from the built release on a few SV-COMP loop tasks where k-induction needs relational invariants
    (e.g. `loop-invgen`, `loop-lit`, `loops-crafted-1` style), with the new setting on and off.
  - Check the log lines `InvariantSupplier: … abduced/proven …` and the verdicts. Check that the correctness witnesses
    still validate (abducts may contain `mod` from Cooper QE; `InvariantBacktranslation.weakenToBacktranslatable`
    must handle or drop them).
- **Benchmark**: the reduced SV-Benchmarks definition (commits c425bfe605 / 70bbe48191), on vs. off. Compare the
  solved count and CPU time with the `compare-benchmark-logs` skill. Watch for supplier time going into QE when
  abducts are rarely proven.

## Decision 2026-12-12: bit-vectors, Houdini first, time limit per abduction

Benchmark `results.2026-12-12_20-29-13` (abduction vs. hudini-no-abduction): 11,538 vs. 11,653 correct, 68 tasks
gained and 183 lost. In 78% of the Bitvector toolchains (10% without abduction) and 46% of the Int toolchains (19%
without), the supplier never finished its first round. Thread dumps of two reproduced stalls
(`hardness_wrappers_wrapper_a_file-1`, Bitvector; `eca-rers2012/Problem03_label54`, Int) show both in the first
quantifier elimination of an abduction query, not in the maximum universal subset:
- Bitvector: `QuantifierPusher` simplified with `SIMPLIFY_DDA` against the whole bit-vector step. Each check was a
  solver call of 7–8 s, on terms of DAG size 1–2. The step was never checked for its theory: only the goal and the
  context were.
- Int: `eliminateLight`'s context simplification (PolyPac) on the step of a loop with hundreds of branches,
  CPU-bound for minutes.

The user's decisions:
- **Bit-vectors directly**, with no BV→Int translation. `TransitionAbducer.isSupported`/`supports(from, to)` allow
  Int, Real, BitVec and Bool in the goal, the context and the step. A bit-vector equality is split unsigned and
  signed.
- **Houdini first, on the same thread.** `CandidateStrengthener` is a work list. `process()` checks the interpolants
  first, then abduces one query at a time. It yields to new messages and to the probation watch, and stops at the
  first new candidates.
- **Exact rewrites** in `AbductEnumerator`:
  - premise conjuncts without a forbidden variable stay outside of the ∀;
  - the elimination simplifies with `POLY_PAC`, without solver calls. The solutions are still simplified with
    `SIMPLIFY_DDA` against the small premise.
- **A time limit per abduction query**: preference "Time limit per abduction of invariant candidates (ms)", default
  5000, a child timer. A query that runs out of time has no abducts; the global timeout still propagates. This is the
  one exception to the no-budget rule above, taken because of the evidence that single eliminations do not end.
