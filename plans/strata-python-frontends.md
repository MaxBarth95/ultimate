# Python (and Laurel) → Strata Core → Ultimate: end-to-end test

## Context

Branch `strata-frontend` lets Ultimate Automizer verify Strata Core (`.core.st`) via the Lean exporter
`trunk/source/StrataToBoogie` and the source plugin `trunk/source/StrataCoreParser` (steps 0-14, `docs/strata-frontend/PLAN.md`).
Strata has front ends that produce Core from other languages. The question: can Ultimate now verify a program written
in another language by going `source → Strata Core text → Ultimate`? Test it with Python via
[Strata-Python](https://github.com/strata-org/Strata-Python), and with Laurel (the intermediate language of the Python
path). Outcome: a measured answer (which programs get through, with which verdicts vs. Strata's own), and a ranked list of
blockers. **Report only — no changes to exporter or plugin in this session.**

Facts found while planning:
- Strata-Python pins the same revisions as our exporter: Strata `f4cb7326`, StrataDDM `65a27693`, plausible `4bdad1f4`,
  Lean `v4.35.0`. So the Core it prints is the dialect our exporter parses.
- `pyTranslateLaurel <file.python.st.ion>` (Strata-Python `StrataPython/Cli.lean`) translates Python → Laurel → Core and
  prints to stdout. It prints the pair `(Core.Program × List Message)` with `IO.print`, so the output is wrapped as
  `(<program>, [<messages>])` and must be unwrapped. The program text comes from `ASTtoCST.lean`'s
  `instCoreProgramString` (DDM concrete syntax), so it should reparse; this is the first thing to verify.
  Fallback if it does not: `pyAnalyzeLaurel --keep-all-files <dir>` writes `<prefix>.<n>.<phase>.core.st` per phase (same printer).
- Strata's own verdict: `pyAnalyzeLaurel <file.python.st.ion>` (`RESULT:`/`DETAIL:` lines). Expected verdicts for 461
  corpus programs: `StrataPythonTest/expected_laurel/*.expected`, tests in `StrataPythonTest/tests/*.py`.
- Python → Ion: `python -m strata_python.gen py_to_strata --dialect dialects/Python.dialect.st.ion in.py out.python.st.ion`
  (pip packages `StrataDDM/Python/strata` and `Strata-Python/Python/strata-python`). The dialect file is committed, so
  Python 3.12 (installed) suffices for parsing; 3.14 only needed to regenerate it (`uv python install 3.14` if 3.12 fails).
- Local `~/Documents/GIT/Strata/Strata-CLI` (0534f77) is built and already has StrataPython `ff69b878` in
  `.lake/packages`, unbuilt. Its `strata` binary has `laurelToCore <file>` ("translate a Laurel source file to Core and
  print to stdout") and `laurelAnalyze`, but no Python commands.
- Laurel inputs: 15 `*.lr.st` files under `Strata-CLI/.lake/packages/Strata/{StrataTest,StrataLaurel/Tests}`.
- Existing eval driver to copy patterns from: `docs/strata-frontend/eval/run.py` / `run.sh` (Automizer with
  `trunk/examples/programs/regression/strata/AutomizerBpl.{xml,epf}`, 60 s, own `-data` per run, bundled z3 on PATH).

## Steps

1. **Build the tools** (scratch dir `/tmp/claude-1000/s/960417565011/scratchpad/strata-python/`):
   - Copy Strata-CLI's `.lake/packages/StrataPython` checkout there (or clone Strata-Python at `ff69b878`), copy
     `Strata`, `StrataDDM`, `plausible` from Strata-CLI's `.lake/packages` into its `.lake/packages` (README trick of
     StrataToBoogie), then `lake build pyTranslateLaurel pyAnalyzeLaurel`. Only StrataPython compiles.
   - `uv venv` (Python 3.12) and `pip install` the two Python packages.
   - Build `strataToBoogie` if stale (`lake build` in `trunk/source/StrataToBoogie`), and Ultimate per the
     `ultimate-build-test` skill; check the StrataCoreParser jar in the product is the current one (memory: check product jars).
2. **Smoke test, handwritten Python** (~6 programs, safe and unsafe twins: int arithmetic + assert, if/else, while loop with
   a bound, function call with a precondition-style assert, list/dict use, a deliberately wrong assert). Per program:
   `py_to_strata` → `pyTranslateLaurel` → unwrap → `x.core.st`; then
   (a) `strata verify --type-check x.core.st` (does the printed Core reparse?),
   (b) `strataToBoogie x.core.st x.bpl` (exit code / diagnostic),
   (c) Ultimate `-tc AutomizerBpl.xml -s AutomizerBpl.epf -i x.core.st` (result: verdict or `UnsupportedSyntaxResult` + construct),
   (d) `pyAnalyzeLaurel` for Strata's verdict.
   If (a) fails on the printed text, try the `--keep-all-files` fallback, then classify (a mismatch in Strata's printer
   is a reported blocker, not fixed here).
3. **Sample of the corpus**: ~50 programs from `StrataPythonTest/tests` that have an `expected_laurel` file, chosen to
   cover the categories (arithmetic, control flow, loops, functions, lists/dicts, strings, classes, exceptions) and both
   expected `RESULT`s that are verdicts (not only "User error"). Same four stages, scripted.
4. **Laurel**: the 15 `.lr.st` files plus 2-3 handwritten ones: `strata laurelToCore` → `.core.st` → stages (a)-(c),
   with `strata laurelAnalyze` as Strata's verdict.
5. **Driver**: one script `docs/strata-frontend/eval/frontends.py` (+ `frontends.sh` wrapper like `run.sh`, all paths on the
   command line, resumable CSV per stage, `python3 -I`) for steps 2-4; results in
   `docs/strata-frontend/eval/frontends.csv`. Inputs that are ours (handwritten `.py`/`.lr.st`) go to
   `docs/strata-frontend/eval/frontends/`.
6. **Write-up** `docs/strata-frontend/python.md`: setup commands, the pipeline, results table per program
   (stage reached, Ultimate result, Strata result, agreement), blockers ranked by how many programs each stops
   (greedy order like `census.md`, using the plugin's rejection messages), and what that means for "Ultimate verifies
   Python". Link it from `PLAN.md` status line. Commit on `strata-frontend` (no push).

## Verification

- Every row of `frontends.csv` traces to a log file; spot-check 3 rows by rerunning the stage commands by hand.
- For each program Ultimate decides, compare with `pyAnalyzeLaurel`/`laurelAnalyze`; any opposite verdict is investigated
  and explained in the doc (it would be a soundness issue of the exporter/plugin, or a semantics difference).
- At least one handwritten program reaching an Automizer verdict end-to-end, or a precise statement of the first blocker
  every program hits.
