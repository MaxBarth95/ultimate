# Running the pipeline by hand

The commands of sections 2 to 4 were run on 2027-01-01 on the development machine. Section 1 describes how that machine was set up; it was not repeated from scratch.

## 1. Preparation (once)
Needed: Linux with `systemd-run`, Java 21, Python 3 with a virtual environment, a Solidity compiler `solc`. The two repositories lie next to each other:

```
<root>/ultiamte-CVL               Ultimate, branch cvl
<root>/certora-prover-cfg-smt     the Certora fork, branch cfg-smt
```

Set these in each shell:

```bash
export REPO=<root>/ultiamte-CVL FORK=<root>/certora-prover-cfg-smt
export JAVA_HOME=<Java 21>  SOLC=<path to solc>
```

**Build the fork** (about 23 minutes the first time, 1 to 3 minutes later). Rust is not needed:

```bash
cd $FORK
export CERTORA=$FORK/target/installed
./gradlew copy-assets -x fried-egg -x gimli-dwarf-jsondump \
  -Pjava.version=21 -Pkotlin.warningsAsErrors=false -Dorg.gradle.jvmargs=-Xmx3g
```

The script expects the Python environment with Certora's packages in `$FORK/.venv`. If it lies elsewhere, make a link.

**Build Ultimate** (slow):

```bash
cd $REPO/releaseScripts/default && ./makeFresh.sh
```

## 2. The two steps by hand

**Step A: export.** One file per rule:

```bash
W=$(mktemp -d)
$REPO/scripts/cvl2cfg.sh $REPO/plans/cvl/loops/t.conf $W/t
```

This took 48 seconds and prints `5 rules, 10 files`. Without a `.conf`:

```bash
$REPO/scripts/cvl2cfg.sh <contract.sol>:<Contract> <rules.spec> <new directory>
```

**Step B: check a rule** with Ultimate:

```bash
cd $REPO/releaseScripts/default/UAutomizer-linux
./Ultimate -data $W/ws -tc config/AutomizerStrata.xml -s config/cvl-Reach-Automizer_Default.epf \
  -i $W/t/airdropPaysWhatItCounts.cfg.json | tee $W/ok.log | grep '^RESULT'
```

| File | Expected answer |
|---|---|
| `airdropPaysWhatItCounts.cfg.json` | correct |
| `airdropBadPays.cfg.json` (planted bug from the fifth payment on) | incorrect |
| `airdropPaysWhatItCounts-rule_not_vacuous.cfg.json` | **incorrect, which is good here:** the end of the rule can be reached |

The first two took about a minute, run at the same time. Give each run its own `-data` directory. There is no time limit; add `timeout 200` in front if you want one.

## 3. In one step
Ultimate can start the export itself:

```bash
cd $REPO/releaseScripts/default/UAutomizer-linux
./Ultimate -data $W/ws2 -tc config/AutomizerStrata.xml -s config/cvl-Reach-Automizer_Default.epf \
  --stratacfg.path.to.cvl.exporter $REPO/scripts/cvl2cfg.sh -i $REPO/plans/cvl/conf/certora/safe.conf
```

- One violated rule makes the whole answer "incorrect"; each rule has its own result above.
- This way does not check that the end of a rule can be reached. Use the two steps if that matters.

## 4. Reading the answer

| `RESULT:` line | Meaning |
|---|---|
| proved your program to be correct | Holds, under Certora's model (below) |
| proved your program to be incorrect | Violated. The trace is in the log under `CounterExampleResult`, with the line of the spec |
| could not prove your program ... Reason: ... | Unknown. For example `conf/certora/hash.conf`: "a hash of more bytes than Certora models" |

- **For `satisfy` it is the other way round:** "correct" means that the state can be reached.
- **What a proof assumes:** by default, a call to an unknown contract does not change the caller's storage. So reentrancy is not covered.

## 5. Options (environment variables)

| Variable | Effect |
|---|---|
| `CVL_LOOPS=0` | Unroll all loops, as Certora does. Try this if a rule fails because of a variable in a loop |
| `CVL_REENTRANCY=1` | Unknown calls may change the caller's storage |
| `CVL_REACHABLE=3` | Check invariants from the constructor on. Then run `scripts/cvl-reach.py <directory>` |
| `CVL_SOLVE=1` | Certora solves the rules itself; nothing is exported |
| `CVL_TIMEOUT=600` | Seconds for Certora (default 300) |

Settings files in `config`:

| File | For |
|---|---|
| `cvl-Reach-Automizer_Loops.epf` | Rules with loops, above all facts about each element of an array. Needs a build from after 2027-01-01 |
| `cvl-Reach-Automizer_Default.epf` | All others, and a second try if the first file runs out of time |
| `cvl-Reach-Automizer_Quantifiers.epf` | Specs with quantifiers and no loops |

## 6. If something goes wrong

| Problem | What to do |
|---|---|
| Exit code 1 | Contract, spec or `.conf` is wrong; see `<directory>/certora/run.log` |
| Exit code 4 | Something is not supported. The other rules are still there; `settings.json` lists the refused ones |
| Exit code 2 | A tool is missing, or Certora failed |
| "is not empty" | The output directory must be new or empty |
| `.conf` with `prover_args`, or with files above its directory | Not supported |
| Was my loop kept? | `grep 'loops of' <directory>/certora/run.log` |

## 7. Tests of the exporter

```bash
cd $FORK && ./gradlew test --tests 'cfgsmt.*' -x fried-egg -x gimli-dwarf-jsondump \
  -Pjava.version=21 -Pkotlin.warningsAsErrors=false -Dorg.gradle.jvmargs=-Xmx3g
```
