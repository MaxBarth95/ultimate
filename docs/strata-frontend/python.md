# Other languages through Strata: Python and Laurel to Ultimate

Status, 20 December 2026: measured, report only. No change to the exporter or the plugin. 21 December: section on
`Any` added, expected results corrected (v1 versus v2).

## Question and answer

Strata has front ends that translate other languages to Strata Core. Since steps 0-14, Ultimate reads Strata Core. So
can Ultimate verify a Python program by going `program.py → Strata Core → Ultimate`? This was tested with Python, via
[Strata-Python](https://github.com/strata-org/Strata-Python), and with Laurel, the intermediate language of that path.

**The pipeline runs end to end.** 67 of the 71 Core programs the front ends wrote parse and type-check again in
Strata, the exporter accepts them (exit 0), and Ultimate reads them. The other 4 are not closed programs, a problem on
Strata-Python's side (below). **But no program gets a verdict as the front ends write it.** The plugin rejects every one of them, and
the rejections all come from the front ends' preludes.

- **Laurel: blocked only by unused prelude declarations.** Laurel's Core carries a prelude of about 420 declarations
  (heap, sequences, sets, strings, polymorphic helpers), and the plugin rejects a program as soon as one of them is
  unsupported, whether or not the program uses it. An experiment pruned each program to the declarations it reaches.
  Then 11 of 18 Laurel programs reached Ultimate. Ultimate gave 10 verdicts and 1 timeout. 9 verdicts agree with
  Strata's, or decide what Strata leaves inconclusive (two loops without invariants). One verdict is wrong:
  `test_comparisons` gets UNSAFE where Strata proves every assertion. The cause is a bug in Ultimate's Boogie
  preprocessor that has nothing to do with Strata ([below](#an-ultimate-bug-found-on-the-way-functioninliner)).
- **Python: blocked by what the program itself needs.** Strata-Python represents every Python value as the datatype
  `Any`. One of `Any`'s constructors holds a string, and its dictionary model is axiomatised over datatypes. Python's
  `+` is `PAdd`, a function with a body over `Any` that also covers strings (`str.concat`) and lists (the `rec`
  function `List_extend`, applied to the operands). Ultimate expands such a function at each use, so every `x + y`
  brings in strings and a symbolic `rec` application, also on integers. Even pruned, each of the 49 Python programs
  that get this far is rejected for **strings** and for **datatype quantifiers in axioms**. 47 of them are also
  rejected for **`rec` functions applied to non-ground arguments** and for **axioms after a procedure**. Those 47
  include the 8 handwritten ones, down to `x = 5; y = 3; assert x + y == 8`. They need all four constructs before
  Ultimate can verify them. The other 2 need the first two.

These constructs come from Strata-Python's encoding of every value as the datatype `Any`; why it does that, what it
costs, and how its unfinished v2 pipeline would avoid it: [below](#why-every-python-value-is-any).

So for Python, the next support work is these four constructs, in Ultimate's plugin and exporter. `census.md` ranks
strings 2nd for Strata's own corpus, but the other three only 6th, 8th and 10th. Python moves them up. For Laurel, the
next work is to stop rejecting declarations the program does not reach, and to fix the `FunctionInliner` bug.

## The pipeline

```
program.py ──py_to_strata──► program.python.st.ion ──pyAnalyzeLaurel --keep-all-files──► <base>.1.typeCheck.core.st
program.lr.st ──strata laurelAnalyze --keep-all-files──────────────────────────────────► <base>.1.typeCheck.core.st
                                                                                         │
                                        strataToBoogie + StrataCoreParser + Automizer ◄──┘
```

- **Which Core file.** `--keep-all-files <dir>` writes the program after each phase as `<base>.<n>.<phase>.core.st`,
  printed by Strata's `Core.formatProgram` (DDM concrete syntax). The first Core phase, `typeCheck`, comes before
  `callElim` and Strata's other passes, so it keeps the execution semantics the exporter expects (calls enter the
  callee's body). The exporter runs Strata's passes again itself.
- **Not `laurelToCore` or `pyTranslateLaurel`.** `strata laurelToCore` prints the program with `prettyPrintCore`, a
  debug dump that does not parse: datatypes come out as `type:\nField\nType Arguments: ...`. `pyTranslateLaurel`
  prints the pair `(program, messages)` with `IO.print`. The `--keep-all-files` route gives the same text from the
  same pipeline run that produces Strata's verdict.
- **Strata's verdict** comes from the same run: `pyAnalyzeLaurel` prints `RESULT:` and `DETAIL:` lines, and
  `laurelAnalyze` prints one record per obligation (`validityProperty := unsat` is a pass). Both runs used
  `--solver z3 --solver-timeout 10`.
- **Ultimate** runs with `AutomizerBpl.xml`/`.epf` of the regression folder and a 60 s timeout, as in `evaluation.md`.
  It used a copy of `releaseScripts/default/UAutomizer-linux` whose `StrataCoreParser` was compiled from commit
  `90ef65bba3`, the plugin of step 14, and `strataToBoogie` of step 13. A first run with a plugin under development for
  step 15 gave the same verdicts.

### Setup

Strata-Python `main` (`ff69b878`, 17 December 2026) and Strata-CLI `0534f77` pin the same Strata (`f4cb7326`),
StrataDDM (`65a27693`) and Lean (`v4.35.0`) as our exporter. So the Core they print is the dialect `strataToBoogie`
parses.

```
# Strata-Python, reusing Strata-CLI's built packages (as in StrataToBoogie/README.md)
cp -a <Strata-CLI>/.lake/packages/StrataPython Strata-Python
mkdir -p Strata-Python/.lake/packages
cp -a <Strata-CLI>/.lake/packages/{Strata,StrataDDM,plausible} Strata-Python/.lake/packages/
git clone https://github.com/strata-org/Strata-Dyn && git -C Strata-Dyn checkout 59bd7d2
# Strata-Python ff69b878 imports StrataDyn but does not require it: add to Strata-Python/lakefile.toml
#   [[require]]  name = "StrataDyn"  path = "<abs path>/Strata-Dyn"
# then `lake update StrataDyn`, and set plausible back to 4bdad1f in lake-manifest.json and in
# .lake/packages/plausible (lake update moves it to Strata-Dyn's pin, which would rebuild Strata)
cd Strata-Python && lake build pyAnalyzeLaurel pyTranslateLaurel      # 42 min, Strata itself is not rebuilt

# Python side: the committed dialect file suffices, Python 3.12 works
uv venv -p 3.12 venv
VIRTUAL_ENV=venv uv pip install <Strata-CLI>/.lake/packages/StrataDDM/Python/strata Strata-Python/Python/strata-python
```

### Running it

`eval/frontends.sh` runs the stages for a list of programs. All paths go on the command line. Every stage writes a
CSV in the work directory and is skipped when that CSV exists:

```
export FRONTENDS=docs/strata-frontend/eval/frontends STRATA=<Strata-CLI>/.lake/packages/Strata STRATA_PYTHON=<Strata-Python>
cat $FRONTENDS/programs.txt $FRONTENDS/python-sample.txt > all.txt
docs/strata-frontend/eval/frontends.sh trunk/source/StrataToBoogie/.lake/build/bin/strataToBoogie \
  releaseScripts/default/UAutomizer-linux <Strata-CLI>/.lake/build/bin/strata <Strata-Python> venv/bin/python \
  <work dir> --list all.txt
```

Stages (`eval/frontends.py`):

| Stage | What it does |
|---|---|
| core | the front end and Strata's verdict |
| reparse | `strata verify --type-check` on the Core file |
| export | `strataToBoogie` |
| ult | Automizer on the `.core.st` |
| pruned | the experiment below, then reparse and Automizer again |

The joined table is `eval/frontends.csv`, one row per program. `--reparse` rebuilds the Automizer columns from the logs.

### Programs

| Set | Programs |
|---|---|
| `frontends/python/*.py` | 8 handwritten Python programs: arithmetic, branch, loop and list, with safe and unsafe twins |
| `frontends/laurel/*.lr.st` | 4 handwritten Laurel programs: loops with and without an invariant, and a call through a contract that is too weak |
| Strata's `.lr.st` files | 15 files under `StrataLaurel/Tests/CBMC` and `StrataTest/Backends/CBMC` |
| `frontends/python-sample.txt` | 50 of Strata-Python's `StrataPythonTest/tests/*.py`: the 8 whose `expected_laurel` result is a verdict, and every 10th of the other 453 by name. `expected_laurel/` holds the results of Strata-Python's v2 pipeline; the pipeline used here is v1, whose results are in `expected_laurel_v1/` (below) |
| `frontends/empty/` | one empty program per language, used only for the pruning experiment |

## Results

77 programs: 58 Python and 19 Laurel.

| Stage | Python | Laurel |
|---|---|---|
| Strata's own result | 38 success, 15 inconclusive, 4 known limitation, 1 user error | 9 success, 6 failures found, 3 inconclusive, 1 parse error |
| Core file written | 53 | 18 |
| Core parses and type-checks again | 49 | 18 |
| `strataToBoogie` | 49 exit 0, 4 exit 1 (same parse error) | 18 exit 0 |
| Ultimate, as written | 49 unsupported, 4 syntax error | 18 unsupported |
| Ultimate, prelude pruned | 49 unsupported, 4 syntax error | 5 SAFE, 5 UNSAFE, 1 timeout, 7 unsupported |

### Laurel, prelude pruned

| Program | Strata (`laurelAnalyze`) | Ultimate | Agreement |
|---|---|---|---|
| `call_unsafe` | `assert(231)` fails | UNSAFE at `assert(231)` | yes |
| `loop_invariant_safe` | success | SAFE | yes |
| `loop_safe` (no invariant) | inconclusive | SAFE | Ultimate decides |
| `loop_unsafe` (no invariant) | inconclusive | UNSAFE, with a counterexample through the 10 iterations | Ultimate decides |
| `test_arithmetic` | success | SAFE | yes |
| `test_control_flow` | success | SAFE | yes |
| `test_operators` | success | SAFE | yes |
| `test_failing_assert` | `assert(53)` fails | UNSAFE at `assert(53)` | yes |
| `test_opaque_callee` | `assert(230)`, `assert(328)` fail | UNSAFE at `assert(230)` | yes (first failure) |
| `test_comparisons` | success | UNSAFE at `assert(156)` | **no**: Ultimate bug, next section |
| `test_bitvector_types` | 3 fail | timeout | the quantified `as_bvN` axiom (`BvConversions`, known) |
| `test_generic_opaque` | 2 fail | unsupported: polymorphic function and procedure | |
| `test_strings`, `test_strings_loop`, `test_strings_mixed`, `non_ascii_unused_local` | | unsupported: strings | |
| `frame_used_writer`, `frame_unused_writer` | success | unsupported: datatype quantifier in a function body | |
| `test_contract` | Strata's parse error | | the file has a `;` before `}` |

Results are reported in terms of the Core file, not the Laurel source. Lines are Core lines, and labels like
`assert(231)` are Laurel's, numbered by source offset.

### Python

All 49 Python programs that reach Ultimate are rejected, before and after pruning. Greedy order, as in `census.md`:
each line adds the construct that the most remaining programs need, and counts how many programs would then pass the
plugin.

| Construct | Programs that need it (pruned) | Unblocked so far |
|---|---|---|
| strings | 49 | 0 |
| datatype quantifier in an axiom | 49 | 2 |
| axiom after a procedure or lemma | 47 | 2 |
| `rec` function applied to non-ground arguments | 47 | 49 |

A handwritten example, `arith_safe.py`. Its `main` becomes:

```
x := from_int(5);
assert [|assert(24)|]: Any..isfrom_int(x);
...
s := PAdd(x, y);
assert [|assert(73)|]: Any_to_bool(PEq(s, from_int(8)));
```

`PAdd`, `PEq` and `Any_to_bool` are functions over `Any`. Reaching them keeps 91 of the 553 declarations, among them
`Any` with its string constructor, the `rec` functions `List_extend` and `DictStrAny_insert`, and the PySpec dictionary
axioms. Strata-Python itself leaves most of the handwritten programs inconclusive: `arith_unsafe`, both branch
programs, the list program, both loop programs and `param_safe`. These are the programs where Ultimate could add
verdicts once the four constructs are supported.

Without pruning, the Python and Laurel programs are rejected for the same prelude list:
- 24 polymorphic functions, a polymorphic procedure, 2 datatypes with type parameters;
- sets, sequences and strings;
- for Python also lambdas and function-typed values.

## Why every Python value is `Any`

Strata-Python's prelude says it directly: "The Python-through-Laurel pipeline is entirely Any-typed: all user variables
and function inputs/outputs are wrapped in the Any datatype" (`StrataPython/PythonRuntimeLaurelPart.lean`). `Any` is a
tagged union with 12 constructors:

```
datatype Any {
  from_None (), from_bool (as_bool: bool), from_int (as_int: int), from_float (as_float: real),
  from_str (as_string: string), from_datetime (as_datetime: int), from_bytes (as_bytes: string),
  from_DictStrAny (as_Dict: DictStrAny), from_ListAny (as_ListAny: ListAny),
  from_ClassInstance (classname: string, instance_attributes: DictStrAny),
  from_Slice (start: int, stop: OptionInt), exception (get_error: Error)
}
```

Lists (`ListAny`) and dictionaries (`DictStrAny`) are recursive datatypes over `Any`. Every operator is a function over
`Any` that dispatches on the constructors. `PAdd` has 12 cases: bool+bool and bool+int (a bool counts as 0 or 1),
int+int, the int/float mixes, str+str (`Str.Concat`), list+list (`List_extend`) and datetime+int. Any other pair gives
`exception(UndefinedError("Operand Type is not defined"))`, and an `exception` operand is passed on unchanged.

### Why Strata does it

The encoding follows Python's semantics with no type inference, which makes the translation simple and sound:

- **Operators depend on the run-time types.** Which case of `+` applies is known only at run time. A translation to
  fixed types would have to infer it first.
- **Type annotations are not enforced.** `x: int` can still hold a string. A verifier that trusts annotations is unsound
  on exactly the programs whose types are wrong.
- **Type errors are values.** A `TypeError` becomes an `exception(...)` that the next operations pass on, so a program
  with a type error still has a meaning, and the check `!Any..isexception(PAdd(x, y))` before each operation reports it.
- **One encoding covers everything.** Lists with mixed element types, dictionaries with any values, and object attributes
  (`from_ClassInstance` holds a `DictStrAny`) need no encoding of their own.

### What it costs

For Strata's own check, little. Strata sends one z3 query per assertion, z3 handles constructors, testers and selectors
natively, and `Any..isfrom_int(from_int(e))` simplifies away at once. The cost is larger formulas.

For Ultimate, the encoding is the blocker measured above. `x + y` on two integers expands to `PAdd`, and `PAdd` brings
strings, list `rec` functions and, through `Any`, the datatype quantifiers of the dictionary axioms into every program
(the Python table under Results). Even once the plugin supports these constructs, Ultimate's proof search
(interpolation over CEGAR traces) has to work with nested datatypes and 12-way case splits where the program only
computes with integers. That is much harder for interpolation than for Strata's one-shot queries.

### How it could be cheaper

Keep a value as a plain `int`, `bool`, `real` or `string` wherever its type is known, and wrap it in `Any` only where it
is not: at calls into untyped code, when storing into a list or dictionary, and when a variable can hold values of
different types. The type can come from constant propagation, from a flow-sensitive type inference, or from annotations
that are checked once, for example at function entry. Then `x = 5; y = 3; s = x + y` is integer arithmetic, and the
dispatch in `PAdd` disappears where the operand types are known.

Strata-Python is heading this way. Its **v2 pipeline** (`pyAnalyzeLaurel --v2`: resolution, translation, then an
elaboration with bidirectional typing and graded effects, `StrataPython/FineGrainLaurel/Elaborate.lean`) declares
annotated variables with their own types and inserts the `from_int`/`from_str`/... coercions only where a value meets
`Any`. For `arith_safe.py` it gives:

```
var x: int; var y: int; var s: int; var arg$4: Any; var arg$5: Any; ...
x := 5;
y := 3;
arg$4 := x;
arg$5 := y;
exccheck$6 := !Any..isexception(PAdd(arg$4, arg$5));
```

At `ff69b878` this is unfinished. The operators are still the `Any` functions, and the coercion from `x: int` to
`arg$4: Any` is missing, so the run stops with `expected 'Any', got 'int'` (a user error). That is the same for all 8
handwritten programs tested with `--v2`. Strata-Python's `expected_laurel/` (the v2 results) records it for most of its
corpus: of 461 programs, 215 end in a user error and 5 are verified, against 184 verified with v1
(`expected_laurel_v1/`). Once v2 works and has typed operators, it would remove most of what blocks Ultimate on Python:
an integer program would no longer need strings, lists or dictionary axioms.

## An Ultimate bug found on the way: `FunctionInliner`

`test_comparisons` asserts `y < x` for `x = 5`, `y = 3`. Strata proves it. Ultimate reports a counterexample at
`assert y < y`. The Boogie that `strataToBoogie` writes is correct:

```
function $24ov239$24$24lt(x: int, y: int): bool { x < y }
...
assert {:label "assert(156)"} $24ov239$24$24lt(y, x);
```

The bug is in Ultimate's Boogie preprocessor, and plain Boogie shows it (`eval/frontends/inliner-bug/`):

| File | Expected | Ultimate |
|---|---|---|
| `wrong_unsafe.bpl`: `function lt(x, y) { x < y }`, `assert lt(y, x)` with `x = 5`, `y = 3` | correct | incorrect: `assert y < y` |
| `wrong_safe.bpl`: `function ge(x, y) { x >= y }`, `ensures ge(r, x)`, `r := x - 1` | incorrect | **correct** |

`FunctionInliner.processExpression` (`trunk/source/BoogiePreprocessor/.../FunctionInliner.java`, lines 244-253) opens
the callee's scope first. Then it processes each argument inside that scope, with the renamings of the parameters
before it already in place. So in `lt(y, x)`, `x ↦ y` is added for the first parameter, and then the argument `x` of
the second parameter is renamed to `y`. The fix is to process the arguments in the caller's scope before opening the
callee's. Any Boogie input is affected where an argument names a later parameter of the function it is passed to, with
a function that Ultimate inlines (one with a body). Such an input can get a wrong UNSAFE or a wrong SAFE. Here it also
made the postcondition check `ge(r$out, x)` of `call_unsafe` vacuous (`r$out >= r$out`), without changing its verdict.
This breaks `LIMITATIONS.md`'s guarantee "never a wrong verdict" for Strata programs with functions that have a body.
The Strata corpus results of `evaluation.md` were not rechecked for it.

**Fixed** on branch `fix-function-inliner-args` (from upstream `dev`, on origin, not merged): the arguments are processed
in the caller's scope, and two related capture bugs in the same scope code are fixed too (an inlined body inherited the
caller's renamings, and a quantifier in a body did not hide a parameter of the same name). Regression tests:
`trunk/examples/programs/regression/bpl/FunctionInlinerArgumentRenaming01`-`11` on that branch.

## Issues on Strata's side

- **Strata-Python `main` does not build as published.** `ff69b878` imports `StrataDyn.*` (from
  [Strata-Dyn](https://github.com/strata-org/Strata-Dyn)) without requiring the package. A local `require` of Strata-Dyn
  `59bd7d2`, which pins the same Strata, fixes it (Setup).
- **The printed Core is not always closed.** Four Python programs use operations of Strata-Python's own factory
  (`int_bxor`, `int_pow`, `float_pow`, `re_pattern_is_error`, `re_pattern_error_msg`). The printed program neither
  declares nor defines them, so neither Strata (`Unknown variable int_bxor`) nor Ultimate can read it:
  `test_bitxor`, `test_int_pow`, `test_power`, `test_regex_positive`.
- **`strata laurelToCore` prints a debug dump**, not Core that parses (above).
- **Strata-Python's expected results agree with the run.** `StrataPythonTest` keeps two sets: `expected_laurel_v1/`
  for the default (v1) pipeline used here, and `expected_laurel/` for the v2 pipeline (`--v2`). For all 50 sampled programs
  `pyAnalyzeLaurel` gives exactly the result in `expected_laurel_v1/`.

## The pruning experiment

This is not part of the front end. It measures how far programs get once declarations they never use no longer block
them. `prune_core` in `frontends.py` splits the printed Core into top-level declarations, which start at column 0 with
their keyword.
- **Roots.** A declaration is a root if the empty program of the same language does not declare it. Names are compared
  with their digits blurred, because front ends number generated names per program (`$declHole_seqTake$pre0_1059`).
- **What is kept.** Everything the roots reach by name. An axiom is kept when it mentions a kept name, or no name at
  all, and then it keeps what it mentions. Order is unchanged.

Every pruned program type-checks in Strata again. Dropping unreachable procedures only drops checks of the prelude.
Dropping axioms that mention nothing the program reaches can only remove assumptions, so a SAFE verdict on a pruned
program holds for the full one. An UNSAFE one could, in principle, be refuted by a dropped axiom. The UNSAFE verdicts
above are confirmed by Strata or are real (`loop_unsafe`: `total` is 20, not 22). The pruning is by name, and
therefore coarse. For Python it keeps every axiom that mentions `Any`, whether the program needs it or not.

In the plugin, the same idea would be to reject an unsupported declaration only when a checked procedure reaches it.
For Laurel that is the whole difference between 0 and 11 programs reaching Ultimate.
