# Step 8c.1: loops that call other contracts (results, 2026-12-31)

**Warning:** a loop that writes memory can lose this write, so that a wrong proof is possible. See `memory-in-loops.md`; not fixed yet.

Loops stay loops although they call known or unknown contracts or send ether, as designed in `calls-in-loops-design.md`. Not done: summaries and `DISPATCHER`.

## Results
BADGER, 120-150 s per rule, busy machine. Per rule: `loops/calls-results.csv`.

| Programs | Rules | Result |
|---|---|---|
| `R.sol`, `r.spec` | 25 | 11 proved, 6 refuted, 8 unknown; in 3 of the 8 (`lowOk`, `lowBad`, `makeUnrolled`) the loop is unrolled |
| the same with ghosts and a hook, `r-ghosts.spec` | 8 | 5 proved, 3 refuted |
| `T.sol`, `t.spec`: airdrop with a token, payout by `call`, payout by `send` | 5 | 4 proved for any number of receivers (29-71 s), 1 unknown |
| `N.sol`, `call.spec` | 3 | 3 proved |

- **No unsafe rule was proved.** `ownBad` is proved because Certora assumes by default that an unknown call does not change the storage of the
  caller. With `CVL_REENTRANCY=1`, it is unknown.
- The end of every rule can be reached, checked for all of these.
- **Certora alone proves none of the 5 rules of `t.spec`:** it only reports its loop limit.
- **At most 3 rounds, against Certora:** 30 of 33 rules agree. For the other 3 (`askBad`, `differBad`, `sendExact`), Certora finds a violation and
  Ultimate says "unknown".
- Traps: memory left over from the round before (`dirtyOk`), a bug in the fifth round, a call that reverts, nested loops, a loop in the called function.
- The 156 exports of earlier loop programs are the same as before, up to names of locations.

My expectations were wrong for five rules. `lowOk` and `lowBad` are unknown because their loop is unrolled. For three, I changed the expectation after seeing the reason: `sendExact` (the receiver may send ether back; Certora refutes
it, too), `dirtyBad` and `sendBad` (unknown for the reasons below).

## Limits
- **Violations are often "unknown":** always after a call to an unknown contract, and if a call in the loop returns a value, because the memory of the caller is
  not exact in a loop (since step 8a). Example: `airdropBadPays`, where the fifth payment is not counted. Proofs are not affected.
- **Still unrolled:** loops with `delegatecall`, `new`, a low-level call with `abi.encode...`, and all loops with calls if the spec summarises external
  functions. `run.log` gives the reason.

## Differences to the design
- **The input of a call** gets its new value where its length is set, not at the start of the round.
- **Markers of open calls.** A kept loop is cut open during Certora's passes. If it was in a called function, the marker for the end of that call was
  missing. The export stopped with an error; other passes read these markers, too. Now they are added, as Certora does when it unrolls.

## The check
Before each assignment gets a variable of its own, a rule is refused if a variable of a call is left to the next round, if one is read before it is set,
or if a round changes the state without leaving it to the next one. Unit tests treat variables wrongly on purpose; all are refused.
