# CVL (Certora Verification Language) in Ultimate: Certora Prover → `cfg-smt`

## Context

Ultimate should check Solidity contracts against CVL specs. The open-source Certora Prover (GPL-3) already compiles contract and spec together
into **TAC**, a control-flow graph per rule. We translate TAC to `cfg-smt`, which Ultimate's `StrataCfgReader` reads today.

**Decisions (user, 2026-12-29):** go from Certora Prover to `cfg-smt`; one plan per step; start small with rules plus reverts; loops come last, and
only after the user has decided how (step 8); integer mode for now, a bit-vector mode is future work.

## What Certora gives us

- The whole CVL language, through Certora's own compiler.
- Reverts, overflow and `msg.value` checks, since they come from the EVM bytecode.
- Structs in mappings, ether balances and several contracts.
- Our own work for steps 0-7 is one writer, TAC → JSON.

**Loops until step 8.** Certora unrolls loops in each contract method before it builds a rule. By default it *asserts* that the unrolling
is sufficient, so proofs stay sound. `--optimistic_loop` must never be used.

## Pipeline

```
contract.sol + rule.spec --certoraRun (local)--> TAC per rule --new writer--> <rule>.cfg.json --> StrataCfgReader --> Automizer
```

- Certora's option `-dumpPostDSARulesMatching <regex>` already writes the TAC of every matching rule and skips solving.
- **The writer is Kotlin code in a fork of Certora Prover**, called where that dump is written
  (`TACVerifier.toSimpleSimpleDSAAndDump` / `dumpRunResult`), with an option `-dumpCfgSmt`. There it gets typed objects, so a missing case is a
  compile error; reading the `.tac` text would need a second parser.
- The fork stays GPL-3 and separate. Ultimate only reads its JSON output.
- `cfg-smt` and `StrataCfgReader` stay unchanged; in Certora we only add the writer. If a step before step 8 seems to need more, stop and ask.

**Base and location**
- **Ultimate: new branch `cvl`, made from `ultimate-strata`** (da8fbd38eb; this is `ultimate-strata`, renamed on 2026-12-29, plus one commit). It becomes a git worktree in the empty folder
  `ultiamte-CVL/`, so the worktree `ultimate-strata` is not touched.
- It holds everything on our side: `scripts/`, examples and `expected.csv`, this plan in `plans/`, and the change of step 7. Merge new commits of
  `ultimate-strata` in between steps.
- Ultimate is built from this branch, not taken from `strata-study/strata-eval-2026-12` (that build is 48 commits older).
- **Certora Prover fork: its own repository**, `ultimate-fork/certora-prover-cfg-smt/`, branch `cfg-smt` from commit 86fda496. GPL-3 code stays out of the Ultimate repository.
- Creating a fork on GitHub, pushing, or merging into `ultimate-strata` only on the user's word.

## Translation (integer mode)

256-bit words become mathematical integers with a range, and wrap-around is written out with `mod`.

| TAC | `cfg-smt` |
|---|---|
| block, jump, conditional jump | locations; edges `assume c` and `assume (not c)` |
| `AssignExpCmd` | `assign` |
| `AssignHavocCmd` | `havoc`, then `assume` of the value range |
| `AssumeCmd`, `AssumeNotCmd`, `AssumeExpCmd` | `assume` |
| `AssertCmd` | edge `not c` to an error location with Certora's message, edge `true` onward |
| `bool`, `int`, `bv256` | `Bool`, `Int`, `Int` with range 0..2^256-1 |
| word maps, byte maps, ghost maps | `(Array ...)`; several parameters as nested arrays |
| wrapping arithmetic | exact, with `mod` 2^256 |
| bit operations | exact for constant masks and shifts; otherwise an uninterpreted function and an `abstraction` mark |
| storage hashes | uninterpreted functions with injectivity axioms, as in `StorageHashAxiomGenerator` |
| ghost functions and their axioms | `declare-fun`, `axioms` |
| annotations, labels | dropped, except source positions, which become `range` |
| anything else | **error naming the command; nothing is skipped silently** |

An `abstraction` mark makes Ultimate answer "unknown" instead of reporting a false alarm.

## Test programs

| Set | Content | Used in |
|---|---|---|
| Certora's `src/test/resources/**/*.tac` | about 40 small TAC files | step 1 |
| Handwritten | safe/unsafe pairs, one per construct | every step |
| Handwritten, loops | sums, counters, array and storage loops, nested loops, `break`, `continue`, revert in a loop, loop in an internal function, function called twice | step 8 |
| [contracts-verification-benchmark](https://github.com/fsainas/contracts-verification-benchmark), `zerotoken_bank` | 12 specs, 7 contract versions, no external calls or loops, labels | steps 0-3 |
| same, the other cases (`bank`, `vault`, `escrow`, `htlc`, ...) | about 80 specs, mostly with external calls | step 4 |
| [Certora/Examples](https://github.com/Certora/Examples), `CVLByExample` | official specs: ghosts, hooks, summaries, quantifiers | step 5 |

- Few benchmark contracts have loops (only `payment_splitter` and `social_recovery_wallet`, the latter without CVL specs), so loops need our own programs.
- GitHub reports no licence for either benchmark repository: fetch at a pinned commit, do not commit copies.
- **The labels judge the property in prose, not the CVL rule.** Example: `dep-not-revert` is "true" for v7, but the rule leaves `e.msg.value`
  free, and a non-payable function reverts on ether. We keep our own `expected.csv` for the rule, decided before running, next to the label.
- Certora's own verdict, from the same local build, is the main comparison.

## Steps

Each step ends with tests, a short report and a wait for go-ahead. One step, one commit. **Steps 0-3 are the first milestone.**

### Step 0: does it work at all?
- Create branch `cvl` and its worktree from `ultimate-strata`; build Ultimate (`releaseScripts/default/makeFresh.sh`) and check it on the examples of the reader.
- Build Certora Prover locally. Java 21, z3 and solc 0.8.39 are here; **Rust (`cargo`) and `cvc5` on the PATH are missing** (a cvc5 is in
  `strata-study/strata-eval-2026-12/tools/UAutomizer-linux`). Rust builds `tac_optimizer`; check whether we need it, before asking to install anything.
- Run `zerotoken_bank` v1 with `dep-inc-snd-bal` locally, without key and with networking switched off, and dump the TAC.
- Translate that one dump by hand (or a throwaway script) and run Ultimate on it.
- **Done when** Ultimate proves the rule for v1 and refutes `wd-dec-snd-bal` for v3. If word arithmetic or hashes make it fail, solve that before step 1.

### Step 1: the writer for plain TAC
- `CfgSmtWriter.kt`: blocks, jumps, assignments, havoc, assume, assert, Booleans, integers, words, arithmetic, comparisons.
- **Done when** the test `.tac` files with these constructs are exported, read by Ultimate, and agree with Certora's verdict.

### Step 2: storage, hashes and source positions
- Maps, multi-dimensional select/store, hash functions, byte maps, `range` from CVL and Solidity positions.
- **Done when** plain rules of `zerotoken_bank` run on all 7 versions, and error traces name lines of the spec.

### Step 3: reverts, invariants, parametric rules; evaluation of `zerotoken_bank`
- Certora compiles these itself, so this is mostly testing: `@withrevert`, `lastReverted`, `invariant`, `method f`, `lastStorage`.
- `scripts/cvl2cfg.sh <contract> <spec> <outdir>` and a runner with 4 parallel jobs, reusing `strata-study/strata-eval-2026-12/runner.py` where it fits.
- **Done when** all 84 tasks have a result from Certora and Ultimate, and every difference is explained.

### Step 4: external calls and balances
- The remaining benchmark cases. Certora decides what an unresolved call may change; record its settings and assumptions, above all on reentrancy.
- Havoc that Certora adds for such calls gets an `abstraction` mark.

### Step 5: ghosts, hooks, summaries, quantifiers, `satisfy`
- Ghost functions and axioms, `forall`/`exists`; `satisfy` becomes a `cover` location (`cfg-smt` version 2).
- Measure which of the `CVLByExample` specs are exported and decided.

### Step 6: invariants over reachable states
- One graph: constructor, then a loop that calls any contract function, with the invariant checked each round. Built by joining the exported graphs.
- Example: `cbal-ge-bal` is true but not inductive, so an inductive check refutes it. See `step6-design.md`: Ultimate will most likely answer "unknown".
- Needs its own design note first.

### Step 7: Ultimate starts the chain itself
- `StrataCfgSource` already runs an external exporter for `.core.st`; let it do the same for `.conf` files.

### Step 8: loops in the exported file
No loop code before the user has decided on 8a. Investigated 2026-12-29 by reading the source; nothing was run.

**Result: no approach is free of all risks.** The best one avoids the three known risks by design but brings a fourth, which can be contained.

| Risk | Best approach: never unroll, never cut, export early |
|---|---|
| 1. A later pass assumes no cycles | those optimizations are skipped; most needed passes that cannot handle cycles stop with an error |
| 2. Lost markers after a cut | no cut, no markers |
| 3. Hooks and summaries inserted later | exported after they are inserted |
| **4. Values that must be new in each iteration** | **new.** Unrolling also gives each iteration its own copy of the variables of a called contract. In a real loop, iteration 2 would see the old values of iteration 1. Behaviours are lost, so a wrong "safe" is possible |

- **How:** option `-exportCyclicCfg`. Skip `UNROLL` and the optimizations, export in `RuleChecker` right after
  `applySummariesAndGhostHooksAndAxiomsTransformations`. Replace the passes that need a graph without cycles: hashing (`simpleSimpleHashing`), initial values of maps and variables.
- **Size:** about 400-700 lines (estimate), so not a tiny change.

**8a (done 2026-12-30, differently from this section, see `step8-results.md`): only loops without risk 4.** Accept a loop only if its body has no call into another contract, no hook and no CVL summary. All its variables
then belong to one call and really are carried from iteration to iteration. Everything else is rejected by name, as are loops with several entries,
Foundry mode and `satisfy` rules with loops.

**8b: loops with calls, hooks and summaries.** At the loop head, give an arbitrary value to every variable that is not known to be carried over (storage, ghosts, balances, memory of the
surrounding calls). A forgotten variable then causes a false alarm, not a wrong proof. A variable wrongly on the list could still cause one.

**Still open, to check at the start of 8a:** `HookInliner`, `Summarizer` and `StrongInvariantInliner` were not read in full for cycles; whether
Certora still resolves all calls without unrolling; whether Ultimate finds the invariants.

**Done when**
- the handwritten loop programs give the right verdict, among them safe ones that need an invariant and unsafe ones whose bug appears only after several iterations;
- unrolling the *exported file* k times matches Certora for `loop_iter` k (not with Certora's unroller, which would hide risk 4);
- programs without loops give the same verdict with and without the option;
- for 8b: a called contract that reads its own memory from the previous iteration, and a summary with an unset local variable, are refuted.

## Future work: bit-vector mode
Not part of steps 0-8.
- Option `-cfgSmtEncoding int|bv`, default `int`. In `bv` mode, words become `(_ BitVec 256)`, and arithmetic, shifts and bit operations map directly to SMT-LIB.
- Gain: all bit operations are exact, so no `abstraction` marks for them. Price: 256-bit multiplication and division are hard for solvers.
- To solve then: CVL's `mathint` stays an integer, so conversions between words and integers are needed (`ubv_to_int`, `int_to_bv`, which `StrataCfgReader` already reads).
- To prepare now: the writer keeps sorts and operators in one place (`WordEncoding`), so a second encoding does not touch the rest.
- Test: both modes must never give opposite verdicts on the same rule.

## Risks
- **256-bit arithmetic and hashes** may be hard for interpolation. Step 0 tests this first. If it fails there, report to the user; the bit-vector mode is not
  started on our own.
- **Certora's optimizations** run before the dump, so a bug there affects both tools. Compare with them switched off on a few rules.
- **TAC is internal** and can change: stay on the pinned commit.
- **Assumptions of Certora** (hash bounds, loop bounds, summaries) carry over to our verdicts. The writer stores the settings next to each file.

## Verification
- Every construct gets a safe and an unsafe program; an unsafe one that is proved stops the step.
- Kotlin unit tests for the writer; each exported file must be accepted by `StrataCfgReader`.
- Verdicts: Ultimate against Certora and `expected.csv`.
- End to end, from the Ultimate folder:
  `./Ultimate -tc config/AutomizerStrata.xml -s config/cvl-Reach-Automizer_Default.epf -i <rule>.cfg.json`

**Step 8b, 2026-12-31:** hooks have their own design, `step8b-design.md`. It decides after the hooks are in the code, instead of giving arbitrary values to all that may change.
