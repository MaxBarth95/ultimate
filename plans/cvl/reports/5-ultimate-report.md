# Report for the Ultimate team

## In short
Ultimate Automizer can now check Solidity contracts with CVL specifications. The front end is a fork of the Certora Prover that writes `cfg-smt`; the reader is the existing plug-in
`StrataCfgReader`. **Neither the format nor the translation of the graphs was changed.** Ultimate gains a new kind of input: 256-bit arithmetic, arrays, and loops that need invariants.

## What changed in Ultimate
All on branch `cvl` of the fork MaxBarth95/ultimate, not merged.

| Change | Where | Affects others? |
|---|---|---|
| Reads `.conf` files of the Certora Prover by starting an exporter; new setting "Path to CVL exporter" | `StrataCfgSource`, `StrataCfgPreferenceInitializer` | Only `.conf` input. The code that starts the Strata executable is now shared; at a timeout the process is killed |
| **The `RESULT:` line says why an answer is "unknown"** | `ResultSummarizer`, `UnprovableResult`, `UnprovabilityReason` | **Yes, C and Boogie, too.** The start of the line is unchanged, but a script that compares the whole line must be adapted |
| Repeated reasons are listed once, without invalid line numbers | the same | Yes |
| Two settings files for CVL | `trunk/examples/settings/default/automizer/cvl-Reach-*` | No |

Example: `... unable to determine feasibility of some traces. Reason: overapproximation of a hash of more bytes than Certora models (hashing_length_bound is 224)`

**Please review the change to the `RESULT:` line first**, as it is in the core and concerns all users.

The branch also contains a merge of `uparalizer-array-invariants` and commits on k-induction. They are other work and should be reviewed separately.

## What we learned about the strategies
All words are integers here, with range assumptions and explicit wrap-around.

| Rules (time limit) | WOLF | BADGER | SIFA_TAIPAN |
|---|---|---|---|
| 45 loop rules (45 s) | 35 decided | **40** | 35 |
| 45 rules without loops (60 s) | 29 | **31** | - |
| 22 of Certora's examples, 12 with quantifiers (45 s) | **18** | 15 | - |

The machine was busy, so only the comparison counts. No wrong verdict with any of them.

- **BADGER is the default for CVL.** WOLF stays the better choice for quantifiers without loops, so there are two settings files.
- **WOLF and counters:** for one storage loop, none of 741 checked interpolants was inductive; it proved 1, 2, 4, 9, 19, ... iterations one by one.
- **The form of the formula matters.** `i++` was exported as `ite(i+1 < 2^256, i+1, i+1-2^256)`. Without that case, where it is impossible, BADGER decided 43 instead of 40 of the 45 rules (60 instead of 45 s).
  The size of 2^256 did no harm.
- **Marks for inexact edges are valuable.** An `abstraction` mark turns a possible false alarm into "unknown", and the new reason tells the user what to change.

## Problems in Ultimate that we met
None of these is fixed. The files can be exported again with the scripts.

| Problem | Seen with |
|---|---|
| SMTInterpol stops: "The CNF conversion does not support quantifiers" | BADGER, `BankAccounts` (`integrityOfCustomerKeyRule-balanceOf`; also with planted bugs) |
| "No corresponding IProgramFunction" | SIFA_TAIPAN, files with hash functions |
| Timeout in the second iteration on products or quotients of two unknown words | `payment_splitter`, `tinyamm`, `vesting_wallet` |
| Violations under a quantified assumption are rarely found | `CVLByExample`; the solver has to find a whole map |
| No relational invariants with sums, such as "total = sum of all balances" | `cbal-ge-bal`, `zerotoken_bet` |

## Limits of `cfg-smt` for this use
We kept the format as it is. These changes would help:

| Missing | Consequence today |
|---|---|
| Several source files | The trace shows lines of the spec, not of the Solidity contract |
| Maps given by a formula (lambda, block copy) | Arguments copied to memory before a loop become arbitrary: "unknown". (New arrays are recognized and exact) |
| A mark for "this location should be reachable" next to the rule | With a `.conf`, a rule whose end can't be reached is not noticed |

## What Ultimate can use
- **New benchmarks:** more than 200 small loop rules in `../loops`, most with the expected answer in the name, many of them unsafe only after several iterations. The exporter makes `cfg-smt` files
  from them. Only our own programs are in the repository; the benchmark contracts come from other repositories without a clear licence.
- **A comparison** with an industrial tool on the same graphs: 282 tasks without a contradiction (279 of the 726 rules were decided before Ultimate saw them).
- **A new application:** loops in smart contracts, where Certora depends on a bound.

## Suggested next steps
1. Review the reason in the `RESULT:` line, and merge it separately.
2. Fix the two crashes above, or let BADGER skip a solver that fails on quantifiers.
3. Try the strategies on the loop rules that time out, also the new array invariants of the parallel CEGAR loop. The results here were made with a build from before that merge.
4. Decide whether `cfg-smt` should get several source files and maps given by formulas.
5. Decide where the Certora fork should live. It is GPL-3 and must stay outside the Ultimate repository.

How to run it: [instructions](3-run-by-hand.md). Code: [overview](2-code-overview.md).
