# Step 6: invariants over reachable states, design note (2026-12-30)

**Not implemented; for a decision by the user.** Certora's code was only read. The Ultimate results below are from small hand-written models.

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

## Refused in the first version
- several contracts, invariants with quantifiers over storage hashes, loops that Certora does not unroll completely;
- contracts with `receive` or `fallback`, unless we add them: Certora's bounded checker leaves them out, and a proof would miss them.

`require` in `preserved` blocks stays an assumption of the user, as in Certora. Calls to unknown contracts stay marked, so the answer is then "unknown";
a proof still assumes that there is no reentrancy.

## Steps
| | Content | Done when |
|---|---|---|
| 6a | interface and one part per function; bounded file | bounded verdicts agree with Certora's `--range` on 5 small contracts and `zerotoken_bank` |
| 6b | loop file, classes of variables | the loop file unrolled k times agrees with the bounded file; pairs of programs for each class, where a value wrongly carried or wrongly renewed changes the verdict |
| 6c | scripts and a small evaluation | invariants that Certora refutes are compared; every "correct" is explained by hand |

Any unsafe program that is proved stops the step.

**Needs permission:** this adds code to Certora beyond the writer (a new mode next to `BoundedModelChecker`, about 300-500 lines, an estimate). The approved plan
allows only the writer before step 8. `cfg-smt` and `StrataCfgReader` stay unchanged.

**To check first in 6a:** whether the state really survives all passes; whether hashes of storage slots agree between the parts; how the bounded checker treats
transient storage.
