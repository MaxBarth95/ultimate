# Quantified formulas from Strata: quick `unknown`, MBQI last, sequences as z3 `Seq`

## Context

887 of the 903 timeouts of the large test have quantifiers. Correct checks are mostly easy. The run gets stuck on checks that have no
proof: z3 searches for a model with MBQI (model-based instantiation) and does not end. Goal: every other check gets its verdict first, then Ultimate
spends the remaining time on violations. `unknown` never becomes a proof or a violation.

**User decisions (2026-12-28):** one round without MBQI, then MBQI without a limit until the timeout; implement the `Seq` interpretation too.

## Evidence

**1. What blocks the 903 timeouts (all logs read)**

| Stopped in | Programs |
|---|---|
| Trace check | 660 |
| Outside a trace check, waiting for a solver query (mostly Hoare triples) | 181 |
| Interpolants (`TraceCheckSpWp`), including its quantifier elimination and simplification | about 50 |
| Other | about 12 |

- Hoare triples are a second obstacle that the brief did not measure: 686 programs have some that end `unknown`, up to 12 s each, 57,686 s in total
  (about a third of the time of all 903).
- In 383 Python runs, cvc5 had already said `unknown`; z3 with MBQI then used up the rest.
- The stuck paths look like real violations (12 of 12 stuck Rust programs in the sample are named `*wrong*`, `*violates*` or `skipped_*`).

**2. Options, measured directly on the solvers**

| Option | Result |
|---|---|
| z3 without MBQI, paths | 85 of 122 `unsat` (87 with MBQI), rest `unknown` within 0.4 s |
| z3 without MBQI, `{true} edge {false}` | 47 edges: 1.8 s in total, all under 0.1 s; with MBQI 40 of 47 hit my 2 s cap |
| **Only** without MBQI | **loses violations:** in 76 of 244 sampled UNSAFE programs, no sampled path stays `sat`. So MBQI must stay, but last |
| Other modes (cvc5 finite models, MBQI, enumeration; z3 MBQI only, macros), 2 s | 25 stuck programs: 2 `sat`, 1 `unsat`, no way out |
| Sending only relevant axioms | not needed for proofs (already under 0.4 s), and `sat` would mean nothing. Dropped |
| Recursive functions as `define-funs-rec` | all 7 stuck Python paths still time out: other quantified axioms remain. Dropped |
| `Sequence` as z3 `Seq` | `core/e_05735e99f9`: `sat` in 0.03 s; z3 proves all 7 quantified axioms there. **One program only** |

**3. Ultimate's own quantifier elimination** (your question) does not solve this:
- In 29,423 of the 29,953 quantified axioms of the timed-out programs (98 %), every bound variable is an argument of a declared function, as in
  `forall s. length(s) >= 0`. Such a quantifier has in general no quantifier-free equivalent, so elimination leaves it in place.
- It stays useful for quantifiers that interpolation introduces, and remains unchanged. Logged slow eliminations cost 1,682 s in 44 programs, 1,251 s of it
  without any effect. One took 24 s on a formula of DAG size 3, because its simplification asks the main z3, which holds all axioms. Step 1 should make
  exactly these queries fast.

**4. k-induction and parallel trace abstraction**
- k-induction's base case is one query for all checks; `unknown` ends k-induction. Without MBQI it would end quickly, not decide more.
- Parallel TA workers take the main solver command from the IcfgBuilder page, not the one the reader chose. After a merge with `strata-kinduction` they would
  still use MBQI. Not changed here; noted for the merge. The step case is not touched.

## Implementation

Own worktree, branch `strata-quantifiers` from `strata-cfg-reader` (`85f91f63d3`). First step: save this plan as `plans/strata-quantifiers.md`.
No commit, push or merge until you say so. All new behaviour only for programs with quantifiers in axioms, definitions or edges.

### Step 1: one round without MBQI
- `SolverBuilder.ExternalSolver`: new `Z3_NO_MBQI`, i.e. Z3 plus `smt.auto_config=false smt.mbqi=false`.
- **Main solver** (Hoare triples, unifier, simplification, quantifier elimination): `StrataCfgSource.chooseExternalSolverCommand` already picks a command per file for
  regular expressions. Add a command for quantified files, as a setting next to the existing one in `IcfgPreferenceInitializer`; it keeps the present
  memory and 12 s limits. The regular-expression choice wins if both apply.
- **Trace check:** `WolfRefinementStrategy` and `SpiderRefinementStrategy` use `Z3_NO_MBQI` instead of Z3 if `getContentsOfTraceCheck()` has quantifiers
  (new test in `RefinementStrategyUtils`, new factory method in `StrategyFactory`, `IpTcStrategyModuleZ3` gets the solver as a parameter). This class is shared, so C and
  Boogie programs with quantifiers would change too: guard it with a setting, default off, on in the two Strata settings files.

### Step 2: MBQI at the end, without a limit
In `AbstractCegarLoop` / `BasicCegarLoop`:
- An `unknown` path is excluded as today, its location gets UNKNOWN, and the path is remembered.
- **When the retry starts:** when the abstraction is empty, or when it only leads to locations that already have an UNKNOWN path. The second case is needed for loops, where
  the unknown paths never run out. Locations that are no longer reachable are registered SAFE at that moment, so a timeout cannot lose them.
- **Retry:** remembered paths, shortest first, one path of each location before the second of any; z3 with MBQI, no limit except the toolchain timeout.
  - `sat`: UNSAFE (or "could not prove" through an abstraction edge, as today).
  - `unsat`: the path is infeasible. The location becomes SAFE only if it is unreachable in the abstraction and *all* its remembered paths are refuted.
  - `unknown`: stays UNKNOWN, next path.
- Then the CEGAR loop goes on if paths are left. `Result` already ranks UNSAFE and SAFE above UNKNOWN, and UNKNOWN above TIMEOUT.
- To check first: the exclusion must remove only the one path. If the configured error automaton generalizes, throw for this combination.
- **Consequence of "no limit":** the first path that diverges keeps the later ones from being retried. The other verdicts are safe by then.

### Step 3: `Sequence` as z3 `Seq`
Only for remembered paths, before their MBQI query:
- Send the query with sort `Sequence T` as `(Seq T)` and define the known operations (`length`, `select`, `select!`, `build`, `empty`, then `update!`,
  `take!`, `drop!`, `contains`). Operations that are not known stay declared, with their axioms.
- **Soundness:** a graph is violated if *some* interpretation of the axioms allows the run. An axiom is left out only if z3 proves it valid under these definitions
  (checked once per program). All others stay in the query. Only `sat` is used; other answers go on to MBQI.
- Ultimate's term library has no `Seq` sort, so the translation happens when terms are printed for z3, next to `BvIntConversionPrintTerm`. Values of sequence variables
  are not read back; the counterexample says so.
- About 130 timed-out programs have sequence axioms (Laurel 84, Core 26, Rust 16, Boole 2). Before writing Java, repeat the prototype on their stuck paths; if it
  rarely gives `sat`, I report that before going on.

## What to expect
- Mainly verdicts for single checks: `strata verify` does not fully decide 844 of the 903 programs either.
- Violated Python and Rust checks (Verus prelude, dictionary axioms) mostly stay UNKNOWN. No option tested solves them.
- Programs with an undecidable check still use the full 180 s, now with verdicts for the other checks. Some that end early as UNKNOWN today will run longer.

## Verification
- **Unit tests:** command choice; retry order; an UNKNOWN location becomes SAFE only when all its paths are refuted; UNKNOWN survives a timeout; printing of `Seq`,
  and an axiom that is *not* valid in `Seq` is kept.
- **By hand:** `core/e_0fde297d89` (`lenOne` proved, `lenTwo` not), `core/e_05735e99f9` (UNSAFE after step 3), `laurel/e_b6a27594a0` (Hoare triples).
- **Fixed sample, after each step**, one Ultimate at a time, 180 s, same build with settings off and on:

| Group | Programs | Must hold |
|---|---|---|
| Timeouts, all languages | 90 | more checks decided |
| UNSAFE with quantifiers | 80, half of them "lost" without MBQI | after step 2 no violation lost; each difference explained |
| SAFE with quantifiers | 60 | stay SAFE |
| Without quantifiers | 30 | same verdicts, same solver commands |

- **Soundness gate:** no check proved by Ultimate and failed by Strata; every new UNSAFE against Strata `pass` is read by hand.
- Existing regression runs for the changed plugins, with the `ultimate-build-test` skill; compare product jars with `cmp`.
- Results go to `strata-quantifiers-2026-12`. The sample is timed only on mains power and when the parallel run is not disturbed; keep 10 GB of disk free.

## Limits of the evidence
- All solver numbers come from plain queries outside Ultimate. Nobody has run Ultimate without MBQI yet; step 1 is that test.
- The probes for lost violations and edges used a 2 s limit and at most 6 paths per program, on a machine with other load.

## Deviations during the implementation

**Step 2: a second CEGAR round instead of retrying remembered paths.** The plan assumed that an undecided path is excluded alone. That is wrong:
`SimpleErrorAutomatonBuilder` excludes *every* path that ends with the same last edge. After `unknown` on one path, the others of that check are never looked
at, so "SAFE once all remembered paths are refuted" would have been unsound. Now `MbqiRound` starts a new, ordinary CEGAR loop for the UNKNOWN locations, with
MBQI (setting `Second CEGAR round with MBQI for unknown error locations`).
- Only SAFE and UNSAFE of the second round replace UNKNOWN; a timeout there loses nothing of the first round.
- Only locations with an undecided trace are checked again, and only if the trace, an axiom or a definition has a quantifier.
- It throws for concurrent programs, and if the first round is not set to run without MBQI.
- **Limit:** if the first round does not end (a loop that is unrolled without end), the second one never starts.

**Step 3: in the first round, directly after `unknown`.** Without MBQI, z3 decides the sequence queries as well (all 15 `sat` queries of the probe in under 0.2 s), so the
check cannot search for a model without end and need not wait for the second round.
- `SequenceScriptor` (a `Scriptor`) sends `Sequence` as `Seq` and the known operations as definitions. A quantified axiom is left out only if z3 proves it from
  the definitions and what is already asserted. So a wrong definition cannot cause a wrong violation: its axioms are then not provable and stay.
- It never answers `unsat`: Z3's sequences are only one interpretation of the axioms.
- `SequenceTraceCheck` builds the counterexample. It has values for integers etc., none for sequences.
- Setting `Check undecided traces with the sequences of Z3`.

**Probe before step 3** (paths of the 128 timed-out programs with sequence axioms): `sat` for 11 of 26 Core programs (2 paths per program) and 4 of 84 Laurel
programs (14 paths per program); none of 16 Rust programs, whose Verus axioms remain. Strata's verdict for these
15 programs is UNSAFE (4) or UNKNOWN (11), never SAFE. Two Laurel hits were read by hand and are real: `Leb128.decode` reads `input[0]` of an empty input, and
`AmortizedQueue.elementAt` reads past the end for `k = -1`, where Strata's test also expects "precondition could not be proved".

**Settings:** the command for the main solver is a setting of the Strata CFG reader, not of `IcfgPreferenceInitializer`, because Boogie's CFG builder would ignore it.

## Results (2026-12-28)
Sample, one Ultimate at a time, 180 s; stopped after 240 of 260 programs:
- SAFE with quantifiers (60): all SAFE. Without quantifiers (30): same verdicts.
- UNSAFE with quantifiers (80): 77 UNSAFE. 5 violated checks in 4 programs are lost: in `laurel/e_52e989af88` and `laurel/e_b9f31c2d6c` round 1 does not end, in
  `core/e_f9650e5a9b` and `laurel/e_8f09fd776d` round 2 runs into the timeout. So the goal "no violation lost" is **not** met.
- Timeouts (70 of 90 run): 3 UNSAFE, 2 SAFE, 39 UNKNOWN, 22 TIMEOUT, 4 exceptions; 640 checks proved, 4 violated, 3 cover locations reached, in 33 programs;
  none was decided before. The second round decided none of these checks.
- 4 exceptions, all in code not changed here:
  - 2 Python programs: `AssertOrderSmallConstantsFirst` compares every constant with 10 and throws on a string literal. Fixed afterwards: both programs now run
    into the timeout, with 7 checks UNKNOWN each and none decided.
  - `laurel/e_d6184e6bf1`: the preprocessing of the quantifier elimination (`QuantifierPushUtils`) restarts after each change of the formula and throws
    "Probably an infinite loop!" at a fixed number of rounds. Not known: whether the formula really cycles or only needs more rounds.
  - `laurel/e_2829e2283a`: the main z3 answers a `push` of the Hoare triple checker with "Resource limits hit in push". That exception is hidden: the
    `finally` block in `NwaCegarLoop.computeAutomataDifference` then pops a level that was never pushed ("Not enough levels on assertion stack"). The same
    message occurs in the old large test, in `laurel/e_f6b71e9f2d` (its first exception was not checked).

Regression (149 Boogie and 58 C programs, 40 s): no verdict differs from the old tool; one timeout at the limit gives the same answer with 85 s.
All modules build with Maven (`-Dtycho.localArtifacts=ignore`, otherwise stale bundles of `~/.m2` are used). Maven did not run the unit tests; they pass when run directly.
