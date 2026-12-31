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

## A more precise filter (2026-12-31)
`CfgLoops.obstacle` now unrolls less:
- **Balances and values of the transaction** (`balance`, `msg.sender`, `block.timestamp`, ...): the `SummaryCmd` is only a mark behind the code that reads the value,
  for hooks on the instruction. Specs with such hooks still have all loops unrolled.
- **Hooks on storage** count only if one of them matches a command in the loop, by the same matcher that Certora's `HookInliner` uses later. If Certora's storage
  analysis failed for the function, any hook counts, as before.
- Safety net: `CfgSmtWriter` refuses a loop in which a hook, call or summary did end up (unit test `hooksInLoopsAreRefused`).

**First proofs beyond Certora on a contract that is not ours: `BankAccounts`.** Three invariants, each for the three functions that run through the blacklist.
Certora reports all 9 as violated, by its loop limit (3 iterations), and needs `optimistic_loop` to accept them.

| Invariant (120 s) | `isBlacklisted` | `transfer` | `withdraw` |
|---|---|---|---|
| `totalSupplyEqSumBalances` | correct | correct | correct |
| `solvency` | correct | correct | correct |
| `emptyAccount` | correct | correct | timeout |

- Both settings files give these verdicts. The ends of all 9 are reachable, so no proof is empty.
- Two planted bugs that need 5 iterations (`totalSupplyEqSumBalances` of `isBlacklisted`): never proved, but not found either: WOLF times out, BADGER stops with "The CNF
  conversion does not support quantifiers". Without the one quantified assumption, BADGER finds both (about 60 s) and still proves the original; WOLF finds neither.
- `payment_splitter` P5: refuted with its loop kept (35 s).
- `loops/H.sol`, `h.spec`: 9 rules as expected, among them `hookedOk`, whose loop has to be unrolled ("unknown").
- The files of `L.sol`, `M.sol` and `DoublyLinkedList` (126) are identical to before.
