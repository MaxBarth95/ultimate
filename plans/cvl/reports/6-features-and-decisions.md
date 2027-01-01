# Features, design decisions, trade-offs and future work

## New features

**Input**
- Solidity contracts with CVL specs, either as contract and spec or as a Certora `.conf`
- Rules, parametric rules, invariants, `@withrevert`, `lastReverted`, `lastStorage`, `satisfy`
- Ghosts with axioms, hooks, summaries, `forall` and `exists`
- Several linked contracts, ether transfers, calls to unknown contracts

**Checking**
- Loops stay loops: simple and nested ones, with `break`, `continue`, early return and reverts, with storage hooks, with calls and payments
- Invariants from the constructor on, for any number of calls, with `receive` and `fallback` (`CVL_REACHABLE`)
- Optional: unknown calls may change the caller's storage (`CVL_REENTRANCY`)
- A check that the end of a rule can be reached (separate file per rule)

**Answers**
- A reason for each "unknown", such as the loop limit, the hash limit or an unknown call
- Positions in the spec
- A refused rule is named with its reason and does not block the others (when exporting to a directory)

**Tools**
- `cvl2cfg.sh` (export), `cvl-eval.py` (comparison with Certora), `cvl-reach.py` (invariants from the constructor on), two settings files

## Design decisions and their price

| Decision | Why | Price |
|---|---|---|
| Start from Certora's TAC, not from a CVL parser of our own | The whole language, the EVM and reverts come for free | We depend on an internal format, a fork, and Certora's model |
| No Strata in between, only its format `cfg-smt` | Strata would have limited us | - |
| Exporter inside the fork, in Kotlin | Typed access; a missing case is an error | GPL-3 code in a repository of its own; merges with new Certora versions |
| Words as integers | Works well with interpolation and loop invariants | Wrap-around must be written out; bit operations on two unknowns are inexact |
| Export after Certora's optimizations | Small, readable graphs; hashes and storage are resolved | We must trust these passes, also on our cut loops |
| Cut loops and close them again | Certora's passes work unchanged | Each pass has to respect the cut. This caused three wrong proofs, now fixed |
| "Unknown" rather than a possible false alarm | An "incorrect" can be trusted | Some real violations are only "unknown", above all after unknown calls |
| Never use `optimistic_...` | Proofs do not rest on a guessed bound | More "unknown" |
| Refuse rather than guess | No silent gaps | Some rules are not exported |
| Keep loops by default | The goal is to prove what Certora cannot | Some rules that unrolling proves are now harder; `CVL_LOOPS=0` helps |
| BADGER as strategy | Decides more loop rules | Weaker with quantifiers, hence a second settings file |
| No network during the export | Contracts stay on the machine | Needs `systemd-run` |

## What a proof assumes
1. Certora's compiler and its model of the EVM are right.
2. Certora's passes and our exporter are right. There are many tests, but no proof and no independent review.
3. An unknown contract does not change the caller's storage, unless `CVL_REENTRANCY=1`.
4. Different storage hashes do not collide, as in Certora.

## Known limits
- **Unrolled loops:** summaries, `delegatecall`, `new`, low-level calls with `abi.encode...`, `requireInvariant` or calls in a hook
- **"Unknown":** violations after unknown calls; arguments copied to memory before a loop; arrays from `new` inside a loop
- **Not supported:** storage hashes under quantifiers, `prover_args` in a `.conf`, project files above the `.conf`
- **Not together:** kept loops and `CVL_REACHABLE`
- **Hard:** products and quotients of two unknowns, sums over all entries of a map
- **Not evaluated:** large projects; a full benchmark run with the current version

## Future work

| Priority | Topic | Benefit |
|---|---|---|
| 1 | Full benchmark run with the current version | The full numbers are from steps 3 and 4 |
| 1 | Independent review of the kept loops | Wrong proofs are the largest risk |
| 2 | Summaries and `DISPATCHER` in kept loops | More real contracts |
| 2 | `.conf` with `prover_args` and any layout of files; check that rules are not empty | Real projects |
| 2 | Larger, real contracts | Shows where it stops |
| 3 | Exact copies of arguments to memory before a loop | Needs quantifiers or a change of `cfg-smt`; a trial gave proofs, but found no violations |
| 3 | Bit-vector mode (starts in `WordEncoding`) | Exact bit operations |
| 3 | Lines of the Solidity file in traces | Easier to understand; needs a change of `cfg-smt` |
| 3 | Kept loops together with `CVL_REACHABLE` | Invariants of contracts with loops |
| Later | `requireInvariant` in hooks in loops | A design exists; only 1 of 458 specs would profit |
| Later | Give the invariants that Ultimate finds back to Certora | An idea, not tried |
