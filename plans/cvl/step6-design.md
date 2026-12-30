# Step 6: invariants over reachable states, design note (2026-12-30)

**Approved on 2026-12-30 and implemented, with `receive` and `fallback`.** Results: [step6-results.md](step6-results.md). The Ultimate results below are from
the small hand-written models made before.

## What was built differently
- **The loop is not made by joining finished parts.** Certora gets one program without a cycle: constructor, arbitrary state, one round. Only the writer closes the
  loop (`cfgsmt/LoopPoint.kt`). As the round starts with an arbitrary state, all that Certora's passes conclude about it holds for each round.
- Each part (one call, the check of the invariant) is simplified alone first; what another part reads is kept.
- Calls that cannot influence the invariant are left out. A call counts if it changes what the check reads, or what another call that counts reads.
- `--range` always switches on the optimistic options, so the mode has its own option, `-cfgSmtReachable <k>`.
- Only an assert of the spec counts as a violation. Certora also asserts limits of its model (iterations of a loop, length of a hashed string); beyond them the
  answer is "unknown".
- More assumptions between two calls than in the table: the sender is neither 0 nor the contract; one block has one time; a call sends at most 2^128 wei and the
  contract never has more; the code size of the contract is constant.

**Fixes in Certora's bounded checker that this needed** (they are active there, too):
- the value that the constructor gives to an immutable was dropped, so a true invariant about it was refuted;
- two invariants with the same parameter name stopped the run.

Only in the new mode: functions that send ether but write no storage are no longer left out.

## Goal
Certora proves an invariant one call at a time, from any state that satisfies it. If it is true but not inductive, Certora reports a violation from a state
that the contract never reaches. Here the start is the deployed contract, followed by any number of calls.

- A reported violation is a run from the deployment. This fits the rule "no false alarms".
- "Correct" means correct for any number of calls.

## The plan was: join the exported files. That does not work
Each file has its own names for the storage (`CANON29`), and the optimizer may drop what the one rule does not need but the next call does.

## Proposal: use the parts of Certora's own bounded checker
`BoundedModelChecker` (option `--range`) already compiles these parts, with common names for the state and without dropping it:
reset of the storage + constructor, one program per function, the check of the invariant. It chains them up to a fixed length. We take the same parts and

1. add to each part an interface: the state (storage, ghosts, ether balances) when it starts and when it ends, kept alive through the optimizer;
2. run each part **alone** through the usual passes, so that no pass ever sees a cycle;
3. let the writer join the finished parts:

```
deploy --> head --(any function f)--> head
           head --(invariant violated)--> error
```

**Two files per invariant:**
- `<invariant>-loop`: the graph above. "Correct" is a proof. An error found here is real, too.
- `<invariant>-bounded`: at most k calls (default 3). It only finds errors.

| bounded | loop | Answer |
|---|---|---|
| error | any | incorrect, with the sequence of calls |
| any | error | incorrect |
| no error | correct | correct |
| no error | timeout | unknown (no violation within k calls) |

## What Ultimate can do with it (models of 3-4 functions, limits 50 to 100 s)
| Model | Loop | Bounded |
|---|---|---|
| state machine, true but not inductive | correct | - |
| state machine with a bug | incorrect | - |
| flag and balance per user, true | correct, if the storage starts as a constant array; timeout with "all entries are 0" as a quantified formula | - |
| bank, `total >= balance[a]`, wrong withdraw | timeout | incorrect (k = 2, 3) |
| same, right withdraw | timeout | no error (k = 1, 2, 3) |

- The storage must therefore start as a constant array.
- **Correction:** the plan names `cbal-ge-bal` as the example. It will most likely **not** be proved: the proof needs the sum of all balances, which Ultimate does not find
  by itself. The answer would be "unknown" instead of Certora's "incorrect". A ghost for the sum in the spec might help; not tried.

## The risk of a wrong proof
The parts reuse their variables in each round. **Each variable that a part reads before writing it is either state, which is carried over, or an input,
which gets a new arbitrary value in each round.** A mistake either way is bad: a wrong proof, or a false alarm.
So each such variable is put into a class by its marks from Certora, and one that fits no class is **refused by name**.

| Between two calls | Proposal |
|---|---|
| storage, ghosts, immutables, contract addresses | carried over |
| arguments, sender, call data | new |
| transient storage | reset to 0 |
| block number and time | new, but never smaller than before |
| ether of other accounts | arbitrary |
| ether of the contract | may grow, as ether can be forced on it |

## Refused
- several contracts; an invariant with an environment as parameter; a `filtered` clause that leaves out a function that changes the state;
- a variable for which it is unclear whether a call leaves it to the next one, as an immutable whose assignment Certora does not find.

`require` in `preserved` blocks stays an assumption of the user, as in Certora. Calls to unknown contracts stay marked, so the answer is then "unknown";
a proof still assumes that there is no reentrancy.

## Steps
| | Content | Done when |
|---|---|---|
| 6a | interface and one part per function; bounded file | bounded verdicts agree with Certora's `--range` on 5 small contracts and `zerotoken_bank` |
| 6b | loop file, classes of variables | the loop file unrolled k times agrees with the bounded file; pairs of programs for each class, where a value wrongly carried or wrongly renewed changes the verdict |
| 6c | scripts and a small evaluation | invariants that Certora refutes are compared; every "correct" is explained by hand |

Any unsafe program that is proved stops the step.
