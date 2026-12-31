# Earlier "incorrect" results, repeated with the fixed exporter (2026-12-31)

Reason: until step 8b, ghosts of narrow types (`uint8`, `address`) and storage read directly by a spec could have any value, a possible false alarm
(`step8b-results.md`). Exporter: commit `1f8506e` of the fork, default settings.

## Which results
The evaluations of steps 3 and 4 have 209 rules (167 tasks) that were "incorrect", or "incorrect" without the marks for unknown calls. Certora reports each of
them as violated, too. Exported and run again:
- the 30 tasks whose spec has a ghost or reads storage directly, as only they can be affected, and 11 others as a control;
- the 12 `htlc-reveal-*` tasks, whose old "incorrect" rested only on a limit of Certora (see below);
- the violated rules of `CVLByExample` from step 5, `SortedArray`, `ghosts/c.spec` and the reachable-state test with a ghost.

The other 114 tasks were not repeated: their specs have neither ghosts nor direct storage reads, and no control got a range from the fix.

## Result: no false alarm because of the types
- The fix adds a range to 3 of the exported files (`escrow` `recipient-buyer-or-seller` v1 and v2, `vault` `okey-neq-rkey` v2). Their verdicts are the same.
- Every violated rule of the 41 tasks is still violated, at least without the marks for unknown calls.

## False alarms because of limits of Certora, known since step 7
By the old logs, 21 "incorrect" rules rested only on a limit: 18 on the length of hashed data, 3 on the number of loop iterations. Now:

| Rules | Now |
|---|---|
| `htlc` `reveal-auth-owner` v1-v5, `reveal-timeout-after-commit` v1, v3-v6 | unknown (hash limit). By the labels they are correct, so the old "incorrect" was a false alarm |
| `htlc` `reveal-auth-owner` v6, `reveal-timeout-after-commit` v2, `sent-le-init-bal` v1-v6 | unknown; without the marks for calls the rule itself is violated |
| `lottery` `add-player-only-enter`, `players-permanent` (`pickWinner`) | the same |
| `lottery` `any-user-can-picker` | incorrect, now because the rule itself is violated |

`calls/results.csv` has the new verdicts of the 12 `htlc-reveal-*` tasks; the other tasks keep their verdict, as another rule is violated.
In the examples, `BankAccounts` `integrityOfCustomerKeyRule` for `_customers` was "incorrect" only by the loop limit, too. Its loop is kept now: timeout after 120 s.

## Found on the way
`cvl2cfg.sh` fails for a `.conf` whose files lie above it (`../../contracts`), as in `Reentrancy`, and refuses `prover_args`. Not fixed; for this run a changed copy was used.
