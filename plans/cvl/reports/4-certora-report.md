# Report for the Certora team: unbounded loops for CVL with Ultimate

## The talk (5 minutes)

> **What we did.** We connected the Certora Prover to Ultimate Automizer, a software model checker. You write a contract and a CVL spec, as always.
> Your compiler turns each rule into TAC. A small exporter, which we added to a fork of your open-source prover, writes that TAC as a control-flow graph. Ultimate reads the graph and
> checks the rule.
>
> **Why.** Your prover unrolls loops. If the loop may run longer, you have two choices. You get a violation that says "unwinding condition", or you switch on `optimistic_loop` and assume that
> it doesn't. Ultimate works differently. It does not unroll. It searches for a loop invariant, from failed proof attempts, without help from the user. If it finds one, the rule holds for any
> number of iterations.
>
> **An example.** Take a token airdrop: a loop over a list of receivers. In each round it transfers tokens and adds the amount to a counter. The rule says: the contract never pays out more
> than it counts. There are two versions. One is correct. The other has a bug: from the fifth payment on, it forgets to count.
>
> With three iterations, your prover reports both as violated, because of the loop limit. With `optimistic_loop`, it accepts both, the buggy one, too. That is no mistake of your tool:
> the option says that it makes this assumption. But the user can't tell the two contracts apart. Ultimate proves the correct one for any number of receivers and finds the bug in the other
> one. Both together take about a minute on a laptop.
>
> **How we kept the loops.** This was the hard part. Your passes need a program without cycles. So we don't remove the loop, we cut it. What remains is one round that starts with arbitrary values.
> Your passes run on that, and what they learn is true for any round. At the end, our exporter closes the loop again. Loops with storage hooks, calls to other contracts and ether payments
> work, too.
>
> **How well does it agree with you?** On 282 benchmark tasks without kept loops, there was not one contradiction: never does one tool prove what the other one refutes. On two of your own examples,
> `BankAccounts` and `DoublyLinkedList`, we proved eleven checks for any number of iterations that need `optimistic_loop` in your prover.
>
> **What it is not.** It does not replace your prover. It is a prototype, tested on small contracts. Products of two unknown numbers often time out. And without your compiler, there
> would be nothing to check: everything Ultimate proves rests on your model of the EVM.
>
> **What is in it for you?** Three things. A second opinion that shares your front end but proves rules in a different way. An answer for the rules where a user today has to choose between a loop
> alarm and an assumption. And some findings about the prover itself, one of which I would like to show you: a case where a false rule gets `SUCCESS`, without any optimistic option.

*About 500 words, 4 minutes at a calm pace. That leaves a minute for the example on the screen.*

## The example in numbers
Files: `../loops/T.sol`, `../loops/t.spec`. Run again on 2027-01-01, `loop_iter` 3:

| Rule | Correct? | Certora | Certora, `optimistic_loop` | Ultimate |
|---|---|---|---|---|
| `airdropPaysWhatItCounts` | yes | FAIL (loop limit) | SUCCESS | proved |
| `airdropBadPays` | **no** | FAIL (loop limit) | **SUCCESS** | **refuted** |
| `ghostFollows` | yes | FAIL (loop limit) | SUCCESS | proved |
| `payoutPaysAtMost` | yes | FAIL (loop limit) | SUCCESS | proved |
| `lenientPaysAtMost` | yes | FAIL (loop limit) | SUCCESS | proved |

- To be fair: with enough iterations, Certora can reach the fifth payment and so find this bug, too. But the user has to know how many are enough.
- Ultimate's answers for the last three rules are from an earlier run (2026-12-31).
- The two payout rules use Certora's default assumption that an unknown receiver does not change the contract's storage.

## What is better now

| Before | With Ultimate behind the Certora front end |
|---|---|
| A loop is checked up to `loop_iter` | Checked for any number of iterations, if an invariant is found |
| `optimistic_loop` can hide a late bug | Never used. Beyond a limit the answer is "unknown", with the reason |
| An invariant is checked one call at a time and must be inductive | Can also be checked from the constructor on, for any number of calls |
| One way to prove a rule | A second one for the same rules. Both use SMT solvers, partly the same (Z3), but Ultimate asks them different questions |

## How Certora can benefit

### 1. Use it as it is
- **For rules that fail only at the loop limit:** send just those to Ultimate. Its answer needs no assumption about the number of iterations.
- **For auditing `optimistic_loop`:** run Ultimate on rules that were accepted with it. A counterexample is a bug that the assumption hid.
- **As a test of your prover:** two back ends on the same TAC reveal errors in the solving part. They do not reveal errors in the shared compiler and passes.

### 2. Findings about the prover
Base: your commit `86fda496`, run locally, not in your cloud. You may know some of these already.

| Finding | Details |
|---|---|
| **A false rule gets `SUCCESS`** | Arrays of structs or strings in a CVL rule are silently assumed to have at most `loop_iter` elements. So `assert xs.length != 5` succeeds. For arrays of words, the same rule gets `FAIL`. Files: `../loops/Arrays.sol`, `arrays.spec`, rules `rStructs`, `rStrs`. Run again on 2027-01-01 in our fork, without our options |
| **Bounded model checker** | It leaves out functions that only send ether, so a violation through them could be missed. Seen in the code while we reused it |
| **Assumption about unknown calls** | By default, they do not change the caller's storage. We repeated 52 tasks that you prove, with `-havocAllByDefault true` and `-havocUnresolvedCalleeBalance true`: 24 proofs are lost. 7 of these are labelled as incorrect in the benchmark, so the default misses a real violation there. For the others, the option may be too coarse |
| **Storage analysis** | Fails for `addCustomer` in your example `BankAccounts`, so 6 rules get no answer. We used solc 0.8.39; other versions were not tried |

### 3. Take over single parts
- **Exact loop counters** (`BelowMaximum.kt`, 140 lines). Solidity does not check `i++` in `for (...; i < n; i++)` for overflow, so TAC has an addition that may wrap around. If `i < n` holds, it can't. Writing it
  exactly gave us 3 more proofs; it might help your solvers, too.
- **Asserting the array length** (`ProgramGenMixin.lengthBound`), instead of only assuming it. This would fix the first finding. Today it is only active when files are exported.
- **The export itself.** `cfg-smt` is a small JSON format with SMT-LIB formulas, so other verifiers could read your rules as well.

### 4. A possible next step together
Use the loop invariants that Ultimate finds to replace the unrolling in your own prover. We have not tried this.

## What you should know before using it
- **It is a prototype.** The contracts were small, and no large project was tested. We compared only with a local build of your prover.
- **We had wrong proofs during development.** With kept loops there were three causes, for example a pass of yours that dropped a memory write which only the next round reads. Each time, the
  reason was that the pass could not know about our cut loop; **none is a bug in your prover**. All three are fixed, and we then went through all passes. An independent review would be welcome.
- **Many rules give no answer.** Timeouts are common with products and quotients of unknowns. After a call to an unknown contract, a violation is reported as "unknown".
- **Still unrolled:** loops with summaries, `delegatecall`, `new`, or `requireInvariant` in a hook.
- **279 of the 726 benchmark rules** were already proved by your simplifier. They say nothing about Ultimate.
- **Licence:** the fork stays under GPL-3. Ultimate is a separate program that only reads the JSON files.

## Questions you may get

| Question | Short answer |
|---|---|
| Why not just raise `loop_iter`? | It gets more expensive and still never covers all lengths |
| Does it need annotations? | No, the invariants are found automatically. But sometimes none is found |
| How fast is it? | Small loop rules take from 10 seconds to 2 minutes. There is no fair speed comparison with your tool |
| How large is the change to the prover? | About 3,600 lines in 9 new files, and small changes in 20 existing ones |
| Does it cover reentrancy? | Not by default, just as in your prover. There is an option |
| Can we merge it? | Technically it is switched off by default. It would need a review and tests on your side; we have not run your full test suite |
