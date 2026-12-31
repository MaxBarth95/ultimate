# Real contracts with loops: results (2026-12-31)

A small sample, no change of the exporter: `payment_splitter` (benchmark, p3-p5) and all of Certora's `CVLByExample` whose contracts have loops
(`DoublyLinkedList`, `RequireInvariantArray`, `BankAccounts`, `UserDefinedReturnType`, `SqrRoot`). All five `.conf` of Certora set `optimistic_loop`: they assume
that a few iterations are enough. We never do.

**In these contracts, Ultimate does not go beyond Certora yet.** Only the loop of `sqrt` is kept where a rule needs it. The others are unrolled:

| Contract | Why its loops are unrolled | Is this necessary? |
|---|---|---|
| `payment_splitter` | "a call" | **No.** It is `address(this).balance`: Certora stores this opcode as a `SummaryCmd`, and `CfgLoops.obstacle` takes each of these for a call |
| `DoublyLinkedList`, `SortedArray` | storage access, and the spec has hooks | Yes, the hooks are on what the loops read and write: needs step 8b |
| `BankAccounts` | the same | Partly: `isBlacklisted` reads `blackList`, which no hook is about; `balanceOf` is hooked |
| `UserDefinedReturnType` | "a call" | not looked into; no rule reaches the limit |

| Rules that reach a loop | Certora, without `optimistic_loop` | Ultimate |
|---|---|---|
| `payment_splitter` P5 | violated | incorrect, a real violation (11 s; a timeout in step 4, with the older exporter and WOLF) |
| `SortedArray` `incorrect`, insert | violated | incorrect, a real violation |
| `SortedArray`, 3 others | violated, by the loop limit in at least 2 | 2 unknown (loop limit), 1 timeout |
| `DoublyLinkedList`, 5 rules | violated, all by the loop limit | 3 unknown (loop limit), 2 timeouts |
| `SqrRoot` `addLiquidityMonotonicity` | violated, by the loop limit | timeout (120 s), although the loop is kept: division of two unknowns |
| `BankAccounts`, 12 of 24 rules, 60 s | not run | 5 unknown, 4 timeouts, 3 crashes of SMTInterpol with quantifiers |

`BankAccounts` exports 82 files, but `cvl2cfg.sh` ends with an error, with loops kept or not: Certora's storage analysis fails for `addCustomer`.

## Two settings files
| 17 quantified rules, 60 s | WOLF | BADGER |
|---|---|---|
| decided | 10 | 7, all of them also by WOLF |

- `cvl-Reach-Automizer_Default.epf`: BADGER. If a solver fails, the next one is used, as SMTInterpol has no models for quantified formulas.
- `cvl-Reach-Automizer_Quantifiers.epf`: WOLF, for specs with `forall` or `exists`.
- `cvl-eval.py` and `cvl-reach.py` choose per file: quantifiers and no loop -> the second one. With a `.conf`, the user chooses with `-s`.
- Known: on `integrityOfCustomerKeyRule-balanceOf`, BADGER can still stop with "The CNF conversion ..."; WOLF times out.
