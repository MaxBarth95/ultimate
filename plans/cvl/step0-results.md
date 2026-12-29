# Step 0: results (2026-12-29)

Question: can Ultimate decide the graphs that Certora Prover produces? For these four tasks, yes.

`zerotoken_bank` (contracts-verification-benchmark, commit 01251cc3), one plain rule each. The dump was translated by the throwaway script `step0-tac2cfg.py`.

| Contract | Rule | Certora | Ultimate | Automizer time |
|---|---|---|---|---|
| v1 | dep-inc-snd-bal | verified | correct | 1.2 s |
| v1 | wd-dec-snd-bal | verified | correct | 0.9 s |
| v3 | dep-inc-snd-bal | verified | correct | 1.8 s |
| v3 (withdraws `amount - 1`) | wd-dec-snd-bal | violated | incorrect | 1.0 s |

- Counterexample for v3: balance 1, `withdraw(1)` deducts 0.
- The three proofs are not vacuous: with Certora's `rule_not_vacuous` variant (end of the rule must be reachable) Ultimate reports the end as reachable.
- Certora ran without key and without internet sockets (`step0-certora-offline.sh`), and without its two Rust tools.

## What the dumps look like
- These rules are straight-line code; branches did not occur, so the script rejects them. `@withrevert` rules will have them (step 3).
- Storage hashes are already resolved: `balances` is a map `int -> bv256`, no hash function is left.
- Calldata is a map defined by a lambda (`MapDefinition`). The script inlines it at each read, which works because the map is assigned once.
- `safe_math_narrow` is a promise that the value is in range. As in Certora's integer mode, it is translated as the identity.
- Words read from maps need an explicit range assumption at the read. A missing one can only cause a false alarm.
- Many asserts are the constant `true` ("sanity bounds check"); they get no error location.
