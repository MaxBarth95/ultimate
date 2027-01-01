# Code overview

For someone who wants to read or change the code. Two repositories:

- **F**: the fork of the Certora Prover, branch `cfg-smt` (Kotlin, GPL-3)
- **U**: Ultimate, branch `cvl` (Java, scripts, notes)

## The way of a rule

```
contract.sol + rules.spec
   |  U: scripts/cvl2cfg.sh           starts the fork, without network access
   v
Certora Prover (fork)
   |  bytecode and CVL -> TAC         Certora's intermediate language, a control-flow graph
   |  CfgLoops.open                   replaces a loop by one round that starts with arbitrary values
   |  Certora's passes                hooks, summaries, axioms, optimizations
   |  CfgSmtWriter                    closes the loop again and writes SMT-LIB formulas
   v
<rule>.cfg.json                       format cfg-smt
   |  U: plug-in StrataCfgReader      builds Ultimate's control-flow graph
   v
Automizer                             correct, incorrect or unknown (with a reason)
```

## Read the code in this order
1. **An exported file.** Make one ([how](3-run-by-hand.md)) and look at `locations` and `edges`. An edge has one of `assume`, `assign`, `havoc`. An error location is an assertion that fails.
2. **F: `cfgsmt/CfgSmtWriter.kt`** (about 1500 lines). Start with the comment on the object, then `build()` at the end, `command()`, and `translate()`.
3. **F: `cfgsmt/LoopPoint.kt`**, short; its comment explains how loops are kept.
4. **F: `cfgsmt/CfgLoops.kt`** (800 lines): `open`, `addHooks`, `assumeAxiomsLast`, `number`, in the order in which they run.
5. **U: `scripts/cvl2cfg.sh`**; its header describes all options.

## The fork
New files are in `src/main/kotlin/cfgsmt/`, but for the last one:

| File | What it does |
|---|---|
| `CfgSmtWriter.kt` | Translates a rule. Sections are marked with `// ----`: loop, names, edges, expressions, quantifiers, maps, types, hashes, commands, program |
| `WordEncoding.kt` | Arithmetic on 256-bit words, written with integers. A bit-vector mode would start here |
| `BelowMaximum.kt` | Finds where `x + 1` cannot wrap around, as in `for (...; i < n; i++)` |
| `ZeroCopies.kt` | Recognizes block copies that only clear a new array |
| `SpecPositions.kt` | Finds the line of the spec for a command |
| `CfgLoops.kt`, `LoopPoint.kt` | Keep loops as loops |
| `CfgSmtDump.kt` | Writes the files, counts rules that could not be written |
| `verifier/ReachableInvariantExport.kt` | Invariants from the constructor on |

Hooks into existing code:

| Place | Change |
|---|---|
| `IntegrativeChecker.runLoopUnrolling` | calls `CfgLoops.open` before unrolling |
| `InitialCodeInstrumentation` | `addHooks` after the hooks, `assumeAxiomsLast` after the axioms |
| `RuleChecker` | calls `CfgLoops.number`, which also makes the safety checks |
| `TACVerifier` | calls `CfgSmtDump.dump` |
| `SimpleMemoryOptimizer` | keeps writes that the next round needs |
| `ProgramGenMixin`, `EncodingInterpreter` | the assumed length of arrays is also asserted when files are written |
| `Havocer`, `GhostSaveRestoreInstrumenter` | mark values that come from an unknown call |
| `Config` | options `-dumpCfgSmt`, `-cfgSmtLoops`, `-cfgSmtReachable` |

The help text of `-cfgSmtLoops` is out of date: loops with calls and hooks are now often kept, too.

## How a loop is kept
Certora's passes need a program without cycles. So the loop is cut, and closed again at the end:

```
before;  ENTRY(s0);  s := arbitrary;  HEAD(s);  one round;  BACK(s')
```

- `s` are the variables that a round leaves to the next one. The three marks list them in the same order.
- As the round starts with arbitrary values, what a pass finds out about it is meant to hold for every round.
- The writer connects `BACK` with `HEAD` and assigns the values.

**The rule for every pass:** for every state at `HEAD`, it must keep the failing assertions and the values at `BACK`. Three passes broke it; see [`../pass-check.md`](../pass-check.md).
Read that before you add a pass or merge a new version of Certora.

## Ultimate

| File | What it does |
|---|---|
| `scripts/cvl2cfg.sh` | Contract and spec, or a `.conf`, to `cfg-smt` files |
| `scripts/cvl2cfg-conf.py`, `-collect.py`, `-merge.py` | Its parts: check a `.conf`; collect the files and refusals; join the rules into one file |
| `scripts/cvl-eval.py` | Runs Certora and Ultimate on many tasks and compares them |
| `scripts/cvl-reach.py` | Answers for invariants from the constructor on |
| `scripts/certora-tools/tac_optimizer` | Stand-in for a Rust tool of Certora; always answers "undecided" |
| `StrataCfgSource.java` in `trunk/source/StrataCfgReader` | Reads `.cfg.json`, and starts the exporter for a `.conf` |
| `ResultSummarizer`, `UnprovableResult`, `UnprovabilityReason` | The reason for "unknown" in the `RESULT:` line |
| `cvl-Reach-Automizer_Default.epf`, `_Loops.epf`, `_Quantifiers.epf` | Settings; the second one is for loops, the third one for specs with quantifiers and without loops |
| `ArrayElementCandidates.java` in `trunk/source/Library-KInduction` | Proposes loop invariants about the elements of an array; used by `_Loops.epf` |

## Three principles
1. **Nothing is left out silently.** What the writer does not cover raises an error that names it.
2. **An inexact edge has an `abstraction` mark.** A counterexample through it is "unknown", with the text of the mark as reason.
3. **Loop checks refuse if in doubt.** A rule is not exported if it is unclear what a round leaves to the next one.

## Tests

| What | Where |
|---|---|
| Unit tests of the exporter (37) | F: `src/test/kotlin/cfgsmt/CfgSmtWriterTest.kt` |
| Loop programs, more than 200 rules | U: `plans/cvl/loops`. Names mostly end in the expected answer: `...Ok`, `...Bad` |
| Benchmarks with expected answers | U: `plans/cvl/zerotoken_bank`, `calls`, `reachable` |
| `.conf` input | U: `plans/cvl/conf` |

## Common tasks
- **A construct is refused.** The message names the command. Add a case in `translate()` or `command()`, plus a unit test and a safe and an unsafe rule.
- **A loop is unrolled.** `certora/run.log` says why. The reasons are in `CfgLoops.obstacle`.
- **An answer looks wrong.** Look at the `.cfg.json`. Then compare it with `certora/emv*/outputs/PostdsaRule-<rule>.tac`, the program that the writer got.
- **After each change:** compare earlier exports with new ones, and run rules that must *not* be proved. All wrong proofs were found that way.
