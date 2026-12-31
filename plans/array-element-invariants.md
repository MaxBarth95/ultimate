# Plan: loop invariants for arrays written element by element (branch `uparalizer-array-invariants`)

## Context and recommendation

k-induction should prove rules about loops that write an array one element at a time. The fact it needs is "the loop has not reached element `i` yet, or element `i` already has its new value".

**Recommendation:** add one small candidate generator to the invariant supplier. It reads the store index from the loop step and the wanted property from the step into the error. It proposes `k <= i || P` and `k >= i || P`, plus the few side facts these need. The existing Houdini check decides.
- It needs no interpolant, no abduction and no particular strategy.
- **Extending abduction to arrays is not worth it.** `copied` is proved without abduction, and for `cleared` abduction would be the more fragile route (question 2).
- Leave quantified invariants out for now.

**How sure each statement is**
- **[log]/[code]**: read in the logs or the source.
- **[solver]**: checked with z3 5.1.0 or the SMTInterpol jar in `scratchpad/uaut/plugins`, on loops I encoded by hand from the two graphs. This is not Ultimate's own query.
- **[assumed]**: not checked.

Nothing was built, and no file was changed.

Short names:
- `INV` = `trunk/source/TraceAbstraction/src/de/uni_freiburg/informatik/ultimate/plugins/generator/traceabstraction/parallel/invariants`
- `KI` = `trunk/source/Library-KInduction/src/de/uni_freiburg/informatik/ultimate/lib/kinduction`

## Findings

### The candidate is right [solver]

| | `copied` | `cleared` |
|---|---|---|
| Candidate | `k <= i \|\| list[i] == other[i]` | `k <= i \|\| list[i] == 0` |
| Needed for the loop step | `i < n`, and source unchanged (`source[i] == other[i]` is enough) | `zero[i] == 0`; or `n == 0` and `0 <= k` |
| Needed at the exit | `i < n` | `i < before`, `len(list) == 0` |

- With these facts, start, loop step and exit are all `unsat`, so the rule is 1-inductive.
- Without `i < n` (`copied`: loop step and exit), without the source fact (`copied`), or without `i < before` (`cleared`: exit) the query is `sat`.
- If the loop writes `other[k] + 1` instead, the loop step is `sat`, so the candidate is rejected.

### What the runs show [log]

| Rule | CAMEL | WOLF |
|---|---|---|
| `copied` | **proved, also in 6 of 6 repeat runs** (3 with and 3 without abduction) | timeout, 180 s |
| `cleared` | timeout, 180 s | timeout, 180 s |

- In `copied-proof.log` the third refinement leads to versions 4 and 5 (lines 402-403). The step case is `unsat` at k=25 (line 493).
- The invariant contains `(or (< k (+ i 1)) (and source-unchanged (= (select list i) (select other i))))`.

## Question 1: why the fact comes late, only with CAMEL, and not for `cleared`

**It comes from an interpolant, not from abduction.** The supplier has three sources of candidates: interpolant conjuncts (`InvariantSupplier.takeCandidates`, `INV/InvariantSupplier.java:576-600`), split equalities and abducts. In the proof run the last two are 0 (line 405), and three runs prove it with abduction off.

**Abduction never runs on these loops** [code, log]:
- `TransitionAbducer.isSupported` (`INV/TransitionAbducer.java:122-128`) rejects every term with an array subterm. `supports` (`:134-141`) applies this to the whole step.
- The step into the error contains `select`. `CandidateStrengthener.safety` returns at `:297`, before it counts a query.
- A rejected candidate with an array is not repaired (`INV/CandidateStrengthener.java:236`). **This is where a guarded disjunction gets lost**: it is checked once as a whole, goes to the retry pool, and nobody strengthens it.
- Array facts are also dropped from the abduction context (`:355`).
- The "step queries" in the logs are the checks against INIT (`holdsInitially`, `:313`). The 3 to 12 "new candidates" for `cleared` are halves of split equalities, because `propose` counts them as abducts.
- Store and select are therefore excluded before quantifier elimination, not lost in it. No abduction ran out of time.

**Why only the third refinement** [log, solver]:
- The loop runs 0, 1 and 2 times in the first three traces (histograms `[1,1]`, `[1,1,1]`, `[2,1,1]`).
- I recomputed the interpolants with SMTInterpol. With one iteration, the last visit gives `k <= n-1 || list[i] == other[i]`, which is not inductive.
- Only a visit in the middle of the loop, with elements written before and still to be written after, separates `k <= i` from `i < k`. That needs two iterations.
- With two or three iterations the recomputed interpolants, plus source unchanged, `i < n` and `0 <= k`, prove `copied`.

**Why CAMEL and not WOLF** [code, log; the conclusion is likely, not proven]:
- CAMEL asks SMTInterpol for Craig interpolants and then z3 (`CamelRefinementStrategy.java:61-64`). WOLF only uses forward and backward predicates (`WolfRefinementStrategy.java:63-71`).
- In the WOLF runs no published invariant mentions a `select`. The log does not name the sequence a candidate came from.

**Why not `cleared`** [solver, partly open]:
- The recomputed interpolants for 1, 2 and 3 iterations do not prove `cleared`, even with all side facts. They split on concrete numbers (`i = 0`, `k <= 1`, `list[i] <= 0`) instead of naming the property.
- I removed the constant array, the range assumptions and the length conjunct in all 8 combinations. All still fail, so none of these is the cause.
- A simplified loop that writes a variable `z` with `z = 0`, instead of the literal `0`, works from two iterations on. So the literal 0 is the likely trigger. The two encodings also differ in how `n = 0` is stated, which I did not separate.
- In Ultimate the traces for `cleared` have 0, 1, 3 and 7 iterations. The backward predicates for 3 iterations took 35 s, and the trace with 7 did not finish.

## Question 2: the smallest change that works

| Option | Result |
|---|---|
| Only settings: CAMEL, more time | Not enough: `cleared` fails, and `copied` waits for refinement 3 |
| Also check disjunctions of interpolants from several visits | **Tried [solver], no gain**: nothing new for `copied` with 1 iteration or `cleared` with 1 to 3 |
| (a) Abduction on arrays | **Not worth it**, see below |
| (b) **Guarded template** | **Recommended.** Proves both rules without any TA fact [solver] |
| (c) Weakest preconditions through several iterations | Gives `i = k \|\| i = k+1 \|\| ...`. Turning that into `k <= i` is the template again. Only the step into the error is worth using, and (b) does that |
| (d) Something that exists | Jordan loop acceleration handles array writes (`JordanLoopAcceleration.java:246-323`), but as a program transformation with closed forms, not as a source of candidates. An array abstract domain exists in `AbstractInterpretationV2`; I did not evaluate it |

**Why not (a).** The cheap form would replace `select(a, i)` by an integer in the step into the error and join two abducts.
- It only yields `k <= i` if `i < n` is already in the context, so it waits for TA.
- For `cleared`, `i < before` is published only inside an `exists`. `AbductEnumerator` returns nothing if a quantifier is left (`universalClosure`, `:156`).
- Resolving select-over-store in the loop step adds case splits and still needs the generalisation from `i = k` to `k <= i`.
- Abduction is off by default after it lost 183 tasks and gained 68 (`plans/abduction-invariants.md`).

**Quantified invariants (`forall j < k`): leave out.** In both rules `i` is a fixed variable, so the quantifier-free form is enough. Quantifiers would make every later k-induction query harder. They become relevant when the assertion itself is quantified.

## Design

New class `KI/ArrayElementCandidates.java`. It is in Library-KInduction because `Library-KInductionTest` can test it there; TraceAbstraction has no unit test project.

Input: the system, its `PcStepComposer`, services, script. Output: candidates per pc value.

1. **Property.** For each pc value with a step into FINAL, take the composed step and expand defined functions with `FormulaUnLet(EXPAND_DEFINITIONS)`. The Strata graphs wrap `<=`, `and`, `+` in `f.1`, `f.2`, `f.4`. Eliminate the auxiliary and assigned variables, negate, and build the negation normal form. If a quantifier is left, skip this step.
2. **Literals.** From that formula take:
   - `P`: each literal that contains `select(a, t)`, where the loop does not change `t` or any other variable of the literal except `a`;
   - the literals without a loop variable, e.g. `len(list) == 0`.
3. **Store index.** For each step from a loop head to itself, collect every `store(a, e, v)` on such an `a`, with `e` over the variables before the step.
4. **Candidates** at the loop head:
   - `e <= t || P` and `e >= t || P`. Both directions, so no analysis of the direction is needed; Houdini drops the wrong one.
   - the source fact: `P` with `select(a, t)` replaced by `select(c, t)` if a stored value is `select(c, e)`. This gives `source[i] == other[i]` and `zero[i] == 0`.
   - each property literal with `e` replaced by `t`. This gives `i < n` and `i < before`.
   - the literals without a loop variable.
   - for a constant step `d` with `|d| > 1`: `(t - e) mod |d| == 0`.
5. **Other locations:** `P` itself where the loop does not write `a`, and the guarded forms at waypoints inside the loop.

First version: integer indices and one-dimensional arrays only. Anything else gives no candidate.

**Hooks in `InvariantSupplier`**
- `getChecker()` (`:807`) creates the candidates once, as soon as k-induction has built its system. `run()` already wakes up for this, but only for abduction (`awaitsSystemForAbduction`, `:439`); the condition gets the new setting too.
- They are checked **in a Houdini call of their own**. `InductivenessChecker.check` returns `null` for the whole batch if the solver says `unknown` (`:194-195`), so mixing them in could block good interpolant candidates.
- Rejected ones go to the retry pool. Undecided ones do not.
- Skip on nonlinear programs, where only single-variable conjuncts are published anyway (`:669`).

## Question 3: soundness

- The generator only proposes. Publication still goes through `checkAndRemember` (`:619`), which keeps only what `InductivenessChecker` proved.
- **Several locations:** one query covers all pc values. It assumes known facts and remaining candidates at the source, and requires every candidate at the target. INIT has no precondition, so the start is covered too (class comment and `checkRound`, `:207`). A wrong candidate at one location can only cause others to be dropped.
- **Shrinking:** the supplier uses a transferred copy, which is not restricted, and the full-frame `step` it calls keeps every edge (`KI/encoding/PcTransitionSystem.java:1033-1045`). So invariants hold for the whole program and therefore for the shrunk system.
- A mistake in the generator can cost time or a proof, but not cause a wrong verdict.

## Question 4: cost and setting

- **No store on an array of the property, or no unchanged index: no additional solver query.** What remains is composing steps and walking terms.
- To keep that small: first look for `store` and `select` in the edge formulas (`setAbstraction` already visits them, `:253-257`), then compose the steps into FINAL, and the loop steps only if a `P` was found.
- Candidates are bounded by stores times literals, about 10 for each of the two rules. Each Houdini round drops at least one.
- The elimination uses a child timer with the limit of "Time limit per abduction of invariant candidates (ms)", as `TransitionAbducer.abduce` does.
- **Known gap:** composing a large loop step is not covered by that timer. Measure it.

**A setting of its own**, not part of abduction, because abduction is off by default and not needed here:
- Name: "Propose invariants for array elements written in loops".
- Default: **false** until the regression set shows no slowdown, then true in a separate commit.

## Question 5: testing on this branch, and merging

- Test here with Boogie versions of both loops. `ArrayCopy01-Bakhmut.bpl`, `InitAscending01-Izium.bpl` and others in `trunk/examples/programs/loopAcceleration/array/` are additional ready-made inputs.
- **Do not merge `ultimate-strata` into this branch.** The product code of `uparalizer` equals the merge base `ea10a29975`; its 4 commits are two merges, one script and one plan. A simulated merge with `ultimate-strata` reports no conflict.
- After step 4, merge **this branch into a test branch based on `cvl`** (268 commits ahead) and run `c13` and `c15` there. Merge into `cvl` or `ultimate-strata` itself only when you say so.

## Steps

Each step is one commit and can be built and tested alone.

0. **Baseline.** Add the Boogie programs and the settings file. Run them on the unchanged build. Check that the Boogie `copied` and `cleared` behave like the graphs; if `cleared` is already proved, adjust it until it matches.
1. **Log the origin of proven candidates** (interpolant sequence, split, abduct) in `InvariantSupplier`, and count splits separately from abducts in `CandidateStrengthener.propose`. This closes the gap in question 1.
2. **`ArrayElementCandidates` with unit tests**, not yet used.
3. **Setting and wiring:** `TraceAbstractionPreferenceInitializer` (near `:685` and `:1099`), `TAPreferences` (near `:116`, `:259`, `:776`), `ParallelNwaCegarLoop.setUpWorkerThreads` (`:933`), `NwaCegarLoopWithKInduction` (`:401-404`), and the hooks above.
4. **End-to-end tests**, then the regression set.
5. **Test on `cvl`** with the two graphs, CAMEL and WOLF, three runs each.
6. **Default to true**, if step 4 allows it.

## Tests

**Programs**, in a new directory `trunk/examples/programs/regression/bpl/arrayElements/`, first line `//#Safe` or `//#Unsafe`:

| Program | False twin (must stay violated) | Template on a hand model [solver] |
|---|---|---|
| `copied` | writes `other[k] + 1` | proves; twin: candidate rejected |
| `cleared` (`{:const_array}` as in `toolDirectives/ConstArray.bpl`) | writes 1 | proves; twin not checked |
| constant, counting up | stops one element early | proves; twin: error stays reachable |
| counting down | stops at 1 | proves; same |
| step 2, writes `k` and `k+1` | writes only `k` | proves; same |
| step 2, writes only even elements, `i` even | `i` arbitrary | proves only with the `mod` candidate |

Also one program with two loops in a row, one nested loop, and one where the index is changed in the loop (no candidate expected).

**Unit tests:** `trunk/source/Library-KInductionTest/src/de/uni_freiburg/informatik/ultimate/lib/kinduction/ArrayElementCandidatesTest.java`, set up like `KInductionErrorStateTest`:
- the expected candidates for the six loops;
- none without a store, with a changed index, or with a two-dimensional array;
- a property wrapped in a `define-fun`.

**Regression set:** all of `loopAcceleration/array/`, the `.bpl` files in `loopAcceleration/`, the four programs in `plans/kinduction-shrink-ts-examples/`, and the reduced SV-COMP set from `plans/abduction-invariants.md`.
- Compare setting on and off: verdicts, CPU time, k at the proof, and the time to the supplier's first published version.
- Fail on any changed verdict. Look at every task that is more than 10 % and 5 s slower.
- Log the generator's own time and candidate count, so that a slowdown can be attributed.

## Commands

**Build**, from `trunk/source/BA_MavenParentUltimate` (as in `plans/uparalizer-merge-kinduction.md`; `package` leaves the shared `~/.m2` unchanged):
```
mvn -T 1C clean package -Pmaterialize -DskipTests -Dtycho.localArtifacts=ignore
```
The repository's script for a deployable tool is `cd releaseScripts/default && ./makeFresh.sh`. It runs `clean install`, so it does write to `~/.m2`. For a small change, run `mvn -o -q compile` in the plugin directory and patch a scratch copy of the tool.

**Unit tests:** the earlier plan ran them with plain JUnit on the built classes. Through Tycho they are only enabled in the profile `coverage`. This command is [assumed]:
```
mvn -o -Pcoverage -pl ../Library-KInductionTest -am -Dtest=ArrayElementCandidatesTest -DfailIfNoTests=false verify
```

**Run a Boogie program**, from a scratch copy of `UAutomizer-linux`. Not with `AutomizerBplInlineWithBlockEncoding.xml` on this branch: the workers cannot transfer the edges of the block encoding plugin ("Cannot transfer the letter") without commit da8fbd38eb of `ultimate-strata`. Without the plugin, programs whose loop body gets a parallel composition (`Copied`, `Cleared`) fail with the same message.
```
./Ultimate -tc <worktree>/trunk/examples/toolchains/AutomizerBplInline.xml \
  -s <settings>.epf -i <program>.bpl --core.toolchain.timeout.in.seconds 120
```
Settings file: the TraceAbstraction lines of `upa-c.epf` without the Strata-specific ones, with abduction off and the new setting on. `SMT solver=External_ModelsAndUnsatCoreMode` is required; the default is SMTInterpol (`TraceAbstractionPreferenceInitializer.java:313`), with which the supplier stops, as you observed.

**Success:** both rules proved with CAMEL and with WOLF, with the guarded fact published before refinement 2, all false twins violated, no changed verdict in the regression set.

## Risks

- The composed step may hide the store index in an auxiliary variable, so no candidate is found. Unit tests on composed steps show this early. Fallback: use integer variables that the step changes by a constant as `e`.
- More array disjunctions can slow k-induction. Probation (`:708-770`) already handles slow invariants.
- C programs use two-dimensional memory arrays, so they gain nothing from the first version.

## Not determined

- Which interpolant sequence gave the fact in the real run (step 1 answers this).
- The exact reason why the interpolants for `cleared` stay specific.
- The rejected candidates for `cleared`: the log only counts them.
- Whether the `exists` leftovers come from the wrapped functions `f.1`, `f.2`, ... in the graphs. It looks likely, since `exists v. f.2(f.1 0 v)(...)` is trivially true once expanded. Expanding them in the Strata reader could speed up TA on `cvl`; that is a separate change.

## Questions for you

1. Is a separate setting with default false until the regression run is done fine?
2. Is integers and one-dimensional arrays enough for the first version?
3. May step 5 use a temporary branch based on `cvl`?

### Critical Files for Implementation
- /home/max/Documents/GIT/ultimate-fork/uparalizer-array-invariants/trunk/source/Library-KInduction/src/de/uni_freiburg/informatik/ultimate/lib/kinduction/ArrayElementCandidates.java (new)
- /home/max/Documents/GIT/ultimate-fork/uparalizer-array-invariants/trunk/source/TraceAbstraction/src/de/uni_freiburg/informatik/ultimate/plugins/generator/traceabstraction/parallel/invariants/InvariantSupplier.java
- /home/max/Documents/GIT/ultimate-fork/uparalizer-array-invariants/trunk/source/Library-KInduction/src/de/uni_freiburg/informatik/ultimate/lib/kinduction/encoding/PcStepComposer.java
- /home/max/Documents/GIT/ultimate-fork/uparalizer-array-invariants/trunk/source/TraceAbstraction/src/de/uni_freiburg/informatik/ultimate/plugins/generator/traceabstraction/parallel/ParallelNwaCegarLoop.java
- /home/max/Documents/GIT/ultimate-fork/uparalizer-array-invariants/trunk/source/TraceAbstraction/src/de/uni_freiburg/informatik/ultimate/plugins/generator/traceabstraction/preferences/TraceAbstractionPreferenceInitializer.java
