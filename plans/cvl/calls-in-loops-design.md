# Loops with calls and summaries (step 8c, design, 2026-12-31)

Step 1 (calls to known and unknown contracts, payments) is implemented, see `step8c-results.md`. The rest of this text is from before that.
Loops with summaries or `DISPATCHER` are still unrolled, with the reason in `run.log`. By reading the source and a trial by hand; no code was changed.

    for (uint256 i = 0; i < n; i++) token.transfer(to[i], amount[i]);

## Is it worth it?
**The method looks good, but my examples hardly have such loops.**
- None of the 43 loops in the contracts of the two benchmark repositories calls another contract, not even through internal functions (text search). In
  Certora's public tests it is 3 of 39.
- In the logs of my exports, the reason "a call" comes from my own `N.sol`, from an old, too strict filter, and from `UserDefinedReturnType` (2 loops, which
  its rules do not need).
- So the benefit has to be shown on other contracts. Payments to many receivers are a usual pattern, but I have no such contract with a spec.

## What can go wrong
Certora unrolls first. Each copy of a call then has its own variables. In a kept loop, there is one copy for all rounds.

| Kind of variable | In reality | If it is treated wrongly |
|---|---|---|
| **Lasting state:** storage of all contracts, ether balances, nonces, ghosts | stays from round to round | not carried: each round sees the state from before the loop, **wrong proof** |
| **State of one call:** its memory, input, return data, local variables | new in each round | carried or left as it is: round 2 sees leftovers of round 1, **wrong proof** |
| **Memory of a call** in particular | zero when the call starts. Certora sets it once, at the start of the *rule* (`InsertMapDefinitions`), as there is one call per copy | the same |
| **Local variables of a CVL function** used as a summary, without a value | arbitrary in each round | the same value in all rounds: **wrong proof** (`summary-local.spec`) |
| **`CONSTANT` summaries** | the same value in all rounds, on purpose | new in each round: **false alarm** |
| **What an unknown call changes** | arbitrary in each round | nothing to do: Certora's `havoc` is in the loop and runs in each round |

## Design: decide by the kind of the variable, not by an analysis
1. **Lasting state is always carried,** all of it, as soon as the round has a call or a summary: also what no command changes yet, since summaries are put in
   later. Carrying too much is exact, because the round hands on the current value; it only makes the file bigger.
2. **State of a call that starts in the round is always new.** Certora numbers the calls, and each variable has the number of its call, so this can be read off.
   Memory becomes zero, all else arbitrary, at the start of the round. This has to be done before `InsertMapDefinitions` sets the memory at the start of the rule.
3. **Variables of the function with the loop** stay as in step 8a.
4. **Local variables of the spec without a value** are new in each round, as in step 8b. Shared values of `CONSTANT` and `PER_CALLEE_CONSTANT` are not touched.
5. **Anything else is refused by name.**

**When:** Certora puts summaries in twice, before and after the hooks. So the lasting state of the contracts is declared when the loop is opened, and the ghosts right
after the hooks (all ghosts of the spec, if the round has a call or a summary). The new state of the calls is set after the second time. Passes in between never see an old value that may
be out of date.

**Safety check,** on the final program and by a separate rule: in a round, no variable of a call in it may be read before it is set in the same round; and no lasting state may
be changed in a round without being carried. Otherwise the rule is refused. A mistake above then costs an export, not a wrong proof.

### Reverts
A call that reverts must restore the state from before the call, not from before the loop. Certora saves it at each call (`materializeRevertManagement`), in the round, so
this should be right without extra work. It gets tests of its own.

### Unknown calls
Violations stay "unknown", as everywhere since step 4. So for them, only **proofs** gain. Reentrancy is as without loops: Certora's default ignores it, `CVL_REENTRANCY=1` does not.

### Still unrolled
`new` in a loop, `delegatecall` that is not resolved, Foundry, strong invariants, `satisfy` over such loops, and `requireInvariant` in hooks.

## Trial by hand
`loops/P.sol` and `loops/p.spec` have the effect of the calls written into the loop. This is what the export could look like at best; the variables of real calls come on top.
BADGER, any number of rounds:

| Rule | Expected | Result |
|---|---|---|
| `payOneOk`: n payments of 1 lower the balance by n | correct | proved, 30 s |
| `payAllOk`: the balance falls by the sum of all amounts | correct | proved, 46 s |
| `askOk`: a maximum over the answers of an unknown contract never falls | correct | proved, 27 s |
| `payOneBad` (needs 5 rounds), `payAllBad`, `askBad` | incorrect | found, 25-45 s |
| `differsBad`: trap, two answers may differ | incorrect | found, 30 s |

The end of all 7 rules can be reached. **Unlike lists and sorting, these loops need no statement about all elements,** only sums and comparisons. That is what Ultimate is good at.

## Tests before it counts as done
- The rules above with real calls: a token with known code, ether, an unknown contract.
- Traps that must never be proved: a called contract that reads its memory before writing it, after round 1 wrote there; return data of the round before; a summary with a
  local variable without a value; storage of *another* contract that a round changes; a ghost that only a summary changes.
- `CONSTANT` must give equal values in all rounds, `NONDET` must not.
- A call that reverts, with `try`/`catch` and with a low-level call: state of the same round restored, that of earlier rounds kept.
- Nested loops; a called function with a loop of its own; a call before, in and after the loop; a hook on storage that a called contract writes.
- The safety check: each kind of variable treated wrongly on purpose must be refused.
- At most k rounds against Certora with `loop_iter` k. All earlier exports without calls in loops stay identical.

## Size and order
About 300-400 lines in the fork (estimate), in three steps that can each be stopped after:
1. **Calls with known code, and ether payments and other unknown calls,** with the safety check first. Most of the benefit.
2. **Summaries:** `NONDET`, `ALWAYS`, `CONSTANT`, CVL functions and expressions.
3. **`DISPATCHER`:** puts whole functions, with loops of their own, into the round.
