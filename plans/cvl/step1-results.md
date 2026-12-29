# Step 1: results (2026-12-29)

The writer is in the Certora fork (`certora-prover-cfg-smt`, branch `cfg-smt`, package `cfgsmt`), used with
`--prover_args '-dumpPostDSARulesMatching <regex> -dumpCfgSmt true'`. It writes `<rule>.cfg.json` next to Certora's dump.

## Tests
- 12 unit tests pass. Every exact word and integer operation is compared with Certora's own `eval` on edge-case values.
- 18 handwritten programs: Ultimate gives the expected verdict on all. Certora agrees on 16.

| Difference | Certora | Ultimate | Why |
|---|---|---|---|
| `div-zero-int`: the same integer division by 0, twice | equal | may differ | Certora's optimizer merges equal expressions; its encoding gives each its own arbitrary value. Ultimate is the stricter one. |
| `and-abstract`: `x & y <= x` | verified | unknown | `and` of two variables is uninterpreted here; Certora adds axioms. |

- Certora's `.tac` files: 38, of which 18 are in the format the current Certora reads. 13 are exported, 5 have maps and are rejected. Certora
  has a solver verdict for 5 of the 13, and Ultimate agrees with each. For `vc-splitting-b` to `e` the first block had to be renumbered to 0 for Certora.
- Real CVL rules: rejected with the reason "maps", also one that calls no contract, since Certora's setup uses the map `tacExtcodesize`.
  So the first CVL rules through the writer come with step 2.

## Decisions
- An assert is not assumed after it was checked. A word gets its range assumed when it is havoc'd or read before it is written.
- `safe_math_narrow` is a promise of Certora that a value is in range, and is not checked.
- Bit operations are exact for constant shifts and for masks with at most 8 runs of ones, else uninterpreted and marked `abstraction`.
- Programs with loops are rejected until step 8.
