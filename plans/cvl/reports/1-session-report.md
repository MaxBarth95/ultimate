# Session report: CVL in Ultimate

2026-12-29 to 2027-01-01

## In short
Ultimate can now check Solidity contracts against specifications in CVL, the language of the Certora Prover. A fork of the Certora Prover compiles contract and
specification and writes each rule as a control-flow graph in our `cfg-smt` format, which Ultimate already reads.

**The main gain: loops stay loops.** Certora unrolls a loop a fixed number of times. Ultimate looks for an invariant and can prove a rule for any number of
iterations. Example: a token airdrop is proved for any number of receivers in about a minute.

It is a research prototype. It was tested on small contracts, and nothing has been merged.

## What was done

| Step | Result |
|---|---|
| Direction | First idea: translate CVL to Strata Core. Dropped, because Strata would have limited us and Certora's own compiler covers the whole language |
| 0 | Trial with a throwaway script: Ultimate decides rules that Certora compiled |
| 1-2 | The exporter: arithmetic on 256-bit words, maps, hashes, positions in the spec |
| 3 | Reverts, invariants, parametric rules; all 84 tasks of the `zerotoken_bank` benchmark |
| 4 | Calls to other contracts and ether; 198 more tasks from 13 contracts |
| 5 | Ghosts, hooks, summaries, quantifiers, `satisfy`; sample of Certora's official examples |
| 6 | Invariants from the constructor on, over any number of calls, with `receive` and `fallback` |
| 7 | Ultimate reads Certora's `.conf` files itself and gives a reason for each "unknown" |
| 8a | Simple loops stay loops |
| 8b | Loops with hooks on storage stay loops |
| 8c.1 | Loops that call other contracts or send ether stay loops |
| Arrays | Arrays created with `new` before a loop are exact (`5736f0b`) |
| Check | All Certora passes that run on kept loops were checked for wrong proofs |

## Results

### Agreement with Certora, without kept loops

| Set | Tasks | Rules | Contradictions |
|---|---|---|---|
| `zerotoken_bank` | 84 | 273 | 0 |
| 13 contracts with calls and ether | 198 | 453 | 0 |

- "Contradiction" means that one tool proves what the other refutes.
- **279 of the 726 rules say nothing about Ultimate:** Certora's simplifier had already proved them.
- In the second set, Ultimate had a timeout on 4 tasks, and 6 could not be exported because Certora itself stops on them.
- These full runs were made in steps 3 and 4, with an older exporter and other settings. Since then only parts were repeated.

### Beyond Certora
Certora reports all of these as violated, because the loop may run longer than it unrolls:

| Contract | Proved for any number of iterations |
|---|---|
| Token airdrop and payouts (our own test) | 4 rules |
| `BankAccounts` (Certora's example) | 8 of 9 invariant checks; a 9th proof is not counted, as its end may be unreachable |
| `DoublyLinkedList` (Certora's example) | 3 rules |

With `optimistic_loop`, Certora assumes that a few iterations are enough. In a test on 2027-01-01 with 3 iterations, it accepted all five airdrop rules,
**including one with a bug that appears from the fifth payment on**. Ultimate proved the correct airdrop rule and refuted the one with the bug.

## Errors we found in our own work
These could have led to wrong proofs. All are fixed and have tests.

| Error | Fixed in the fork |
|---|---|
| Arrays of structs or strings in a spec were silently assumed to be short (taken over from Certora) | `5c26a00` |
| Reachable-state mode: functions that only send ether were left out | `9a107e9` |
| Kept loops: a Certora pass dropped memory writes that only the next round needs | `59e86ec` |
| Kept loops: a condition after the loop was taken for a fact about each round | `501f506` |
| Kept loops: an axiom over two ghosts compared a new value with an old one | `704356e` |

**Export files with kept loops again if they are older than `704356e`** before relying on a proof. The last three have one cause: Certora's passes do not know about our kept loops.
So all passes were read or tested. A few helper analyses and small rewriting patterns were only tested, so this is not a guarantee.

## What is open
- Arguments copied to memory before a loop, and arrays created with `new` inside a loop: violations are often "unknown".
- Loops with summaries, `delegatecall`, `new`, or `requireInvariant` in a hook are still unrolled.
- No bit-vector mode; hard arithmetic (products and quotients of two unknowns) runs into timeouts.
- No evaluation on large, real projects, and no full benchmark run with the current version.
- With a `.conf`, Ultimate does not check that the end of a rule can be reached.

More: [features, decisions and future work](6-features-and-decisions.md).

## Where everything is

| What | Where |
|---|---|
| Exporter | Certora Prover fork, branch `cfg-smt`, 17 commits on top of `86fda496` |
| Scripts, settings, reader, notes, tests | Ultimate, branch `cvl` |

Branch `cvl` also contains a merge of `uparalizer-array-invariants` (`d49365ada9`), and commits on k-induction that came from other work. They are not part of this project, and the results
here were made with an Ultimate built before that merge.
