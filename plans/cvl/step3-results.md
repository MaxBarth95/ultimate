# Step 3: results (2026-12-29)

Reverts, invariants, parametric rules and `lastStorage`; all 84 tasks of `zerotoken_bank` (12 specs, 7 contract versions).
Writer: commit `fb71f8a` of the Certora fork (branch `cfg-smt`).

## Evaluation
| Expected | Certora | Ultimate | Tasks |
|---|---|---|---|
| correct | correct | correct | 41 |
| incorrect | incorrect | incorrect | 43 |

- **No differences**, neither per task nor for any of the 273 rules (a parametric rule or an invariant counts once per method). Checked a second time
  from the raw logs.
- No timeouts, no approximated edges. Median 8.6 s per file, at most 74 s, with 3 jobs on a busy machine (limit 120 s).
- **70 of the 273 rules say nothing about Ultimate:** Certora's simplifier had already proved them, and the file has no error location. These are
  all 42 rules of `bal-nonneg` and `cbal-nonneg` (14 tasks) and 28 of the 112 of `frontrun-one`. Ultimate decided the other 203: 139 correct, 64 incorrect.
- `bal-nonneg` and `cbal-nonneg` are trivial for Certora too (`SANITY_FAIL`): an unsigned number is never negative.
- No proof is empty: Ultimate confirms for all 273 rules that the end can be reached.

Per task: `zerotoken_bank/results.csv`. Expected verdicts with reasons: `zerotoken_bank/expected.csv`. They were decided from the rules and the contracts
before any run of step 3, but the published Certora results of the benchmark had been seen, so they are **not fully blind**.

**Expected is the verdict of the CVL rule, not the label of the benchmark,** which judges the property in prose. Example: `dep-not-revert`
leaves `e.msg.value` free, and a function that is not payable reverts on ether.

## Tests
- 14 unit tests pass.
- 42 small programs: Ultimate gives the wanted verdict on all (`and-abstract-unknown` is meant to be unknown).
- Certora's readable `.tac` files: 17 of 18 are exported, all 17 decided. `vc-wp-Rule-Invertibility` is rejected by name (`ByteLoad`).

## Changes of the writer
- **Variables without a definition:** an optimization of Certora deletes the definition of maps whose content does not matter, and Certora's check of the dump
  then rejects the rule. With `-dumpCfgSmt` the definition is put back as an arbitrary value; the check stays on.
- **Integers stored in word maps** (ether transfers) are stored modulo 2^256. Certora instead assumes that they are in range when read. This can cause a
  false alarm, not a wrong proof.
- **Wrap-around of `+` and `-`** on plain operands is a case distinction instead of `mod`. It is exact too, and solved the timeouts of
  `frontrun-one`. Nested terms still use `mod`.
- **A rule on which Certora stops with an error** makes the run fail. Before, Certora reported success with 12 of 16 combinations missing.

## Scripts
```
export SOLC=<solc> JAVA_HOME=<Java 21>
scripts/cvl2cfg.sh <contract.sol[:Name]> <rules.spec> <outdir>
scripts/cvl-eval.py run plans/cvl/zerotoken_bank/expected.csv <benchmark>/contracts/zerotoken_bank <workdir> --jobs 4
scripts/cvl-eval.py table plans/cvl/zerotoken_bank/expected.csv <workdir>
```
`cvl2cfg.sh` runs offline, refuses `--optimistic_loop`, and fails unless every rule has exactly one file.

## Limits
- One small contract without loops or external calls. The result says nothing about either.
- Both tools share Certora's compiler and simplifier, so a bug there would not show as a difference.
- Error traces name lines of the spec, not of the Solidity file (see step 2).
