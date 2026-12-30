# Step 7: results (2026-12-30)

Ultimate reads a `.conf` file of the Certora Prover itself, and says why an answer is "unknown". Writer: commit `64f3dbf` of the Certora fork (branch `cfg-smt`).

## Use
From the directory of the built Ultimate, with `SOLC` and `JAVA_HOME` set:

    ./Ultimate -tc config/AutomizerStrata.xml -s config/strata-Reach-Automizer_Default.epf \
      --stratacfg.path.to.cvl.exporter <repository>/scripts/cvl2cfg.sh -i <file>.conf

- New setting "Path to CVL exporter" of the plug-in StrataCfgReader. Ultimate runs `cvl2cfg.sh <file>.conf --output <temporary file>`.
- The file has one graph per rule. Each rule gets its own result; one violated rule makes the whole answer "incorrect".
- `cvl2cfg.sh <file>.conf <outdir>` writes one file per rule, as before.

## Options of a .conf
| Options | Treatment |
|---|---|
| what to check and how to compile (`files`, `verify`, `rule`, `link`, `loop_iter`, `packages`, ...) | used |
| `optimistic_loop`, `optimistic_hashing` and the other `optimistic_...` | not assumed, with a message; beyond the limit the answer is "unknown" |
| solvers, reporting, cloud, `rule_sanity` | ignored |
| all others, such as `prover_args`, `auto_dispatcher` | refused by name |

If the compiler named by `solc` is not installed, `SOLC` is used, with a message.

## Reasons for "unknown"
- Going beyond a limit of Certora's model is no longer "incorrect" in the usual mode: more loop iterations than unrolled, a longer hash than modelled,
  recursion, unresolved jumps, too many new contracts. The mark names the limit and its value.
- The `RESULT:` line ends with the reason, e.g. "Reason: overapproximation of a loop with more iterations than Certora unrolls (loop_iter is 2)".
  This is in Ultimate's general result code, so it holds for C and Boogie programs, too. The start of the line is unchanged.
- `cvl-eval.py` stores the reason, `cvl-reach.py` prints it; a timeout is named as such.

## Tests
- `plans/cvl/conf`: 8 `.conf` files (correct, incorrect, unknown because of a loop, a hash and a call, unsupported option, unknown rule, malformed). All as intended.
- Missing setting: an error that names the option. Timeout during the export: Certora is stopped, nothing is left behind.
- Official examples (`CVLByExample`), 9 `.conf` files, 150 s, on a machine busy with other work. Verdicts were not compared with Certora's:

| Result | Files |
|---|---|
| correct | `runImmutable`, `AddressCall`, `runAuctionFixed`, `runBaseOptional` (after a fix for rules with several contracts) |
| incorrect | `runImport` |
| unknown, call to an unknown contract | `ConfInheritance/new_fields` |
| timeout during the export | `Teams/correct`, `Teams/buggy` |
| refused, `prover_args` | `RevertKeyWord/example` |

- 10 tasks of steps 3 and 4 exported again: identical but for the marks. A `.core.st` and a `.cfg.json` file still work.
- 19 unit tests of the writer pass. One reachable-mode test spec with 8 invariants gives the expected verdicts.

## Effect on step 4
By the old logs, 21 of the 198 tasks had an "incorrect" that rested on the hash limit (none on a loop). 13 of them have no other counterexample and are now "unknown"
(`htlc-reveal-*`, `lottery-any-user-can-picker`); 8 stay "incorrect", as another assert is violated. Two of the 13 were run again. The tables of step 4 are not updated.

## Limits
- **Vacuous rules are not noticed** with `.conf` input: the checks that the end of a rule can be reached are left out. `cvl-eval.py` has them.
- One hard rule can use up the time of the others, as all rules share one run. The export counts, too.
- Positions of rules from an imported spec are dropped, as a `cfg-smt` file names one source.
- If one rule cannot be exported, the whole `.conf` is rejected.
