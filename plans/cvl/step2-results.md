# Step 2: results (2026-12-29)

Maps, hashes and source positions in the writer of the Certora fork (branch `cfg-smt`).

## Tests
- 13 unit tests pass.
- 40 small programs (18 from step 1, 22 new ones for maps and hashes): Ultimate gives the expected verdict on all. Certora agrees on all of the
  22 new ones; for `map-range-safe` its simplifier already removes the assert.
- Certora's readable `.tac` files: 16 of 18 are exported. `smt-precise-bytemap-int-store` stores an integer in a map of words, and
  `vc-wp-Rule-Invertibility` has the raw command `ByteLoad`, which is gone when Certora exports a rule. Both are rejected by name.
- `zerotoken_bank`, plain rules, no approximated edges:

| Rule | v1 | v2 | v3 | v4 | v5 | v6 | v7 |
|---|---|---|---|---|---|---|---|
| `dep-inc-snd-bal` | correct | correct | correct | correct | correct | correct | correct |
| `wd-dec-snd-bal` | correct | correct | **incorrect** | correct | correct | correct | correct |

  Certora gives the same 14 verdicts. The end of each rule can be reached (`rule_not_vacuous`), so no proof is empty.
- Two CVL rules without a contract call but with branches (one safe, one unsafe), which step 1 had to reject, agree with Certora.

## Decisions
- A map is an array, with several keys an array of arrays. A word read from a map gets its range assumed.
- `MapDefinition` and `LongStore` are no arrays: the formula is put in at each read. The writer checks that no variable in it changes in between. No
  quantifiers and no constant arrays are needed.
- Hashes: the assumptions of `StorageHashAxiomGenerator`, for the hashes that occur. Left out: large constants in the code are never equal to a
  hash. That can cause a false alarm, not a wrong proof. No export of these rules has a hash, so only the small programs test them.

## Positions
- `range` names the place in the spec. Commands of the contract get the place of the call in the spec.
- **Lines of the Solidity file are not shown:** a `cfg-smt` file has one `source`, and ranges have no file. This needs a change of the format.
- The set-up that Certora adds before the rule has no position (`[?]` in Ultimate's trace).
