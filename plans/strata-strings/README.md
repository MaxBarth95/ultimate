# Probe scripts of the strings plan

Scripts used for the probes in `../strata-strings.md`. They hard-code the paths of the probe session (a scratch
deployment in the session's tmp dir, the cfg-smt exports, the corpus list); adapt the variables at the top before reuse.

- `run1.sh <id> [timeout] [java args]`: run Automizer with the Strata toolchain on one cfg-smt export.
- `runbpl.sh <file.bpl> <epf> [java args]`: run Automizer on a Boogie file (toolchain `boogie-toolchain.xml`).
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
