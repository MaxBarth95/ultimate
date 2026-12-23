# Probe scripts of the strings plan

Scripts used for the probes in `../strata-strings.md`. They hard-code the paths of the probe session (a scratch
deployment in the session's tmp dir, the cfg-smt exports, the corpus list); adapt the variables at the top before reuse.

- `run1.sh <id> [timeout] [java args]`: run Automizer with the Strata toolchain on one cfg-smt export.
- `runbpl.sh <file.bpl> <epf> [java args]`: run Automizer on a Boogie file with `trunk/examples/toolchains/AutomizerBpl.xml`; `U` names the tool directory, `T` the time limit in seconds (default 120).
- `sv.py <ids> <outdir>`: `strata verify` (strataLaurel) on each program, with `--heap-api on` where the export needs it.
- `cmp.py [logdir]`: compare Ultimate's results with `strata verify` check by check; prints WRONG and READ rows.
- `show.sh <id> <label>`: source, Strata verdict and Ultimate counterexample of one check.
- `scan.py`, `list.py`: count string and regex symbols and literals in the exports.
- `summ.sh`: one-line summary per log.
- `all171.txt`: the ids of the 171 exports that use strings or regular expressions.
- `literals/crosscheck.py <Library-SMTLIB classpath> <dir with z3 and cvc5> [export dir]`: compares
  `StringLiterals.decode` with z3 and cvc5 on a table of corner cases and on all literals of the exports: length, the
  code of every character, and that each literal equals its canonical form (`literals/DecodeLiterals.java` is the
  Java side).
- `junit/run_mcu1.sh <old|new> <test class>`: runs one JUnit class outside Tycho, with the baseline jars (`old`) or
  the plugins' `target/classes` (`new`), 600 s per class. `junit/RunMethods.java` runs single test methods. Tycho
  resolves sibling plugins from `~/.m2`, so plugins that depend on changed ones are compiled together in one reactor
  (`mvn -o -q compile -pl ../Library-SMTLIB,../Library-SmtLibUtils` in `BA_MavenParentUltimate`), never installed.

## Boogie string examples (`examples/`)

- `vc.py <solver dir> [names]`: the expected verdict of each program in `trunk/examples/programs/strings`, checked
  with z3 and cvc5 directly (each assertion as one query; the loop by an inductive invariant and one path). A query
  without answer in 60 s is inconclusive, never a verdict.
- `ex1.sh <tool dir> <settings name> <file.bpl> [java args]`: one example with the settings `base0/<name>.epf`
  (the svcomp Reach settings with the strategy replaced; `FIXED_SMTINTERPOL` also sets the solver to SMTInterpol);
  `T` is the time limit (default 300).
- `replay.py <solver dir> <log dir> <examples dir>`: replays the values of the counterexample of each unsafe example
  with z3 (uses `vc.py`'s encodings); the values must be able to violate the failing assertion, and the script also
  says whether they force it.
- `summ4.sh <settings name>`: the verdict of each example against its `//#` marker, the trace-check modules used, and
  the first exception.

## icfg-solver/

Programs for the choice of the ICFG solver (plan item 19): `Det*` each have a symbol whose type contains `RegLan`
(synonym, array, constant, quantified variable, function) and must keep z3, except `DetNone-safe` (regular expressions
only as terms), which gets cvc5. `FreeRegLan-safe`/`-unsafe` (a havocked `RegLan` variable) test plan item 20: SPIDER's
cvc5 trace check gets "Regular expression variables are not supported" and z3 takes over; the safe one is proved, the
unsafe one gives "unable to determine feasibility" (z3 answers unknown). Run with `ex1.sh <tool> <settings> <file> -ea`.
