# Certora's passes on kept loops: which can cause a wrong proof?

Checked 2027-01-01 at fork commit `501f506`, by reading the passes and with rules that must not be proved. No code was changed.

**Result: one more wrong proof, not from an optimization but from how ghost axioms are assumed. I found no other.**

## The question for each pass
A kept loop is cut: the variables get arbitrary values at `HEAD`, the round follows, and the program ends at `BACK`. A pass is safe if it keeps, for *every* state at `HEAD`, the failing
asserts and the values at `BACK`. It can fail in three ways: (A) it drops what only our marks use, (B) it reasons backwards from the asserts or from code after the round, (C) it relates the
arbitrary values to those from before the loop.

## Wrong proof: an axiom over two ghosts (C, open)
- **When:** an axiom mentions two or more ghosts, e.g. `axiom aa <= zz`, and the loop changes at least two of them (through hooks). Axioms with `init_state` are not affected.
- **Cause:** `AxiomInliner` assumes the axiom after each assignment to one of its ghosts, also after the arbitrary values at the start of a loop. These come one after the other, so the first
  assumption is about the new `aa` and the **old** `zz`. The writer moves it into each round, which then assumes e.g. `aa <= 0`.
- **Example:** `axUpBad`, `axUpReachBad` (`loops/q-axioms.spec`) and `axMapDownBad` (`loops/q-axioms-maps.spec`) are false, but proved. Which rule is hit depends on the order of the ghosts.
  Certora refutes them for `n <= 4`.
- **Fix, tried by hand on the exported files:** without the first assumption, all three are refuted, and `axOk` is still proved.
- **Proposal:** give all variables of the loop their arbitrary values first, then assume the axioms. A step right after `AxiomInliner` that moves the assignments up; about 20 lines and tests.
- **Safeguard, worth adding with it:** the writer refuses an assumption at the start of a loop that reads the value from before the loop of a variable that the loop changes. This would have
  found the bug, and catches later ones of kind C. Needs a check that it does not refuse correct exports.
- **Earlier results:** none affected. No spec used so far has an axiom over two ghosts, other than `init_state` ones.

## Read, no problem found
| Pass | Why |
|---|---|
| `removeUnusedAssignments`, `optimizeAssignments`, `TACDSA` | our marks count as uses |
| `LastAssertsAsAssumes`, cutting after the last assert, dead ends | off for programs with kept loops (`coiOptimizations`) |
| `IntervalsRewriter`, `InfeasiblePathAnalysis` | reason backwards, but the end of a round now ends the program, which gives them no fact |
| `Pruner`, `ConstantPropagator`, `TernarySimplifier`, `GlobalInliner`, `BytemapInliner`, `NegationNormalizer`, `PatternRewriter`, `BranchAwareSimplifier` | conclude forwards from what is known; know nothing about the arbitrary values |
| `DefinitionalEqualitySubstitution`, `BoolOptimizer`, `BytemapScalarizer`, `BytemapConeOfInf` | leave variables alone that our marks use |
| `DiamondSimplifier` | does not merge branches with our marks; values needed later are found with our marks |
| `OverflowPatternRewriter` | a result used by our marks counts as used |
| `SimpleMemoryOptimizer` | `removeUnusedWrites` is fixed (`59e86ec`); copy loops count our marks; dead partitions are read by nobody |
| `boundArrayIndices`, `DisjointHashesMaterializer`, `FPMonotonicityInstrumenter`, `InsertMapDefinitions` | their assumptions are about values at one place, not across the loop |
| Storage passes (`SpillLoadForwarder`, `StorageLoopSummarizer`, `StorageLoopPeeler`, `StorageSplitter`, ...) | run before the loops are cut |

`-assumeNoUnderOverflows` would leave out behaviours, with or without loops. It is off, and `cvl2cfg.sh` refuses `prover_args` in a `.conf`.

Not read line by line: `PatternRewriter`'s single patterns, `HeuristicalFolding`, `StorageHashSimplifier` apart from its assumptions, and the helper analyses. For these there are only the tests.

## Tests (`loops/`, default settings, 80-90 s)
| Spec | Checks | Result |
|---|---|---|
| `q-rounds.spec` (`Q.sol`), 19 rules | values that only the next round needs: overflow checks, branches, Booleans, packed storage, arrays, hashes, nested loops, reverts | 19 as expected |
| `q-memory.spec` (`C5.sol`), 4 rules | memory copied in a round, read in the next | 3 as expected, `freshBad` unknown (known gap: arrays from `new`) |
| `q-axioms.spec`, 4 rules | axiom over two ghosts | **2 wrongly proved** |
| `q-axioms-maps.spec`, 2 rules | the same with ghost maps | **1 wrongly proved** |
| `q-axioms-one.spec`, 4 rules | axiom over one ghost, or two of which the loop changes one | 4 as expected |

With `CVL_REACHABLE` (the loop over calls), a false invariant with the same kind of axiom is refuted, so that loop does not show the problem in this one test.
