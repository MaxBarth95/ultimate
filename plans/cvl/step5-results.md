# Step 5: results (2026-12-30)

Ghosts, hooks, summaries, quantifiers and `satisfy`. Writer: commit `ddc9ae4` of the Certora fork (branch `cfg-smt`).
As the full runs take hours, this step uses samples.

## Writer
- **Ghosts, hooks, summaries:** nothing to do, Certora turns them into maps, assignments and assumptions. Ghost axioms arrive as quantified assumptions.
- **Quantifiers:** `forall`/`exists` over the values of the CVL type of the variable. What is assumed about a term in the body, as that a word read from
  a map is in range, is assumed for all values of the bound variables.
- **`satisfy`:** a `cover` location (version 2 of the format). Ultimate says "correct" if it can be reached, "incorrect" if not, like Certora.
- **`ecrecover`:** one unknown function, as in Certora.
- **Refused by name:** storage hashes and computed slots under a quantifier. Our assumptions about hashes hold for the terms that occur, not for all values;
  quantified, they contradict each other and would prove anything.
- `cvl2cfg.sh`: a rule may have several files, one per `satisfy` and one for its asserts.

## Tests
- All unit tests pass. 17 new small programs give the wanted verdict; the 59 older ones give the same as before.
- Whole chain on `ghosts/C.sol` with `ghosts/c.spec`: Certora and Ultimate agree on all 7 rules (base and step of the invariant count apart):
  5 correct, 2 incorrect, namely a `satisfy` that cannot hold and a wrong assert. Two reachability checks of rules time out after 80 s.

## Certora's official examples (`CVLByExample`, commit `6348aa1c`)
11 of 70 specs, picked by feature. All 11 are exported without a refusal; before, quantifiers stopped 7 of them wholly or in part.
In `structs`, Certora fails on 6 rules itself. `optimistic_loop` and `optimistic_hashing` were removed from the settings.

Up to 8 rules per spec, 90 s each (43 rules; 7 of them left nothing to prove):

| Certora | Ultimate | Rules |
|---|---|---|
| correct | correct | 31 |
| incorrect | incorrect | 2 |
| correct | timeout | 4 |
| incorrect | timeout | 3 |
| incorrect | unknown because of the marks for unknown calls | 3 |

- **No contradiction.** The 3 unknown ones are incorrect without the marks.
- `AlwaysVsConstant` is not in the table, as its rules have several files. 6 of its files and the 4 files of two `satisfy` rules in other
  examples were run apart: 9 verdicts, all consistent with Certora's, and one timeout.

## Limits
- **Counterexamples under a quantified assumption are hard:** the solver has to find a whole map. This is behind the reachability checks that time out, and
  probably the three `emptyAccount` timeouts.
- 59 of the 70 specs were not tried.
- Certora's advanced sanity checks (`rule_sanity advanced`) make files that `cvl2cfg.sh` rejects.
