# StrataCfgReader, steps U6a, U6, U7, U6c: report

Corpus: the 2,609 programs of the comparison of 2026-12-20 (cfg route: Strata-fork `cfg-export` bd9ab9ac, exported
graphs unchanged). Verdicts: AutomizerStrata.xml with strata-Reach-Automizer_Default.epf, 60 s toolchain timeout, 4
runs at a time, compared with the Boogie route (step 14) on the full-set programs both routes accept.

Times in this report are not comparable with the comparison's: the machine ran other sessions' jobs (load average
21 to 29 on 8 cores), and wall-clock times doubled for both changed and unchanged programs.

## U6a: solver settings

Baseline (comparison, e9701aaeab): of 79 full-set programs both routes accept, 69 had the same verdict, 1 the opposite
verdict, 7 were errors, 1 timeout, 1 unknown.

Changes:

- MathSAT divides by zero as SMT-LIB 2.6 says, as Strata, Z3 and Bitwuzla do: `(bvudiv x 0)` is all ones and
  `(bvurem x 0)` is `x`. MathSAT's mode 1 leaves the result unspecified, which its help still calls the SMT-LIB
  semantics (it was, before SMT-LIB 2.6). New TraceAbstraction setting "MathSAT divides by zero as SMT-LIB", off by
  default (C keeps mode 1), on in strata-Reach-Automizer_Default.epf; it runs MathSAT with
  `-theory.bv.div_by_zero_mode=0`. This fixes the wrong UNSAFE of e_39ac92b2e0.
- WOLF uses a solver only if it supports every sort the trace check meets. These are the sorts of the trace and of
  every symbol in the script of the ICFG, since a trace check declares all of them
  (`SmtFunctionsAndAxioms.transferAllSymbols`). Bitwuzla only without integers, reals, strings, datatypes and parametric
  sorts; MathSAT only without arrays whose index or value sort is Bool. The arrays over Bool were rejected by MathSAT,
  not SMTInterpol (`Arrays with Bool as argument are not supported`).
- The term classifier also records the sorts of quantified variables: `(exists ((a Int)) true)` has no subterm of sort
  Int, and three programs still sent integers to Bitwuzla.

Result on the 79 programs: 76 same verdicts, 0 opposite, 0 errors. Remaining differences:

| Program | cfg route | Boogie route |
|---|---|---|
| e_0f56940737 | SAFE (was ERROR) | TIMEOUT |
| e_82a1fef297 | TIMEOUT | UNSAFE |
| e_c88faf020b | UNKNOWN | SAFE |

## U6: declarations and axioms

The reader replays `declare-sort`, `declare-fun`, `declare-const`, `define-sort` (without parameters) and `define-fun`
in Ultimate's script; `define-fun-rec`, `define-funs-rec` and parametric `define-sort` are reported as unsupported,
with their range. A function without parameters becomes a program constant (`ProgramConst`), the others a
`ProgramFunction`. Axioms that every graph has become global axioms (`SmtFunctionsAndAxioms`); the other axioms of a
graph become an edge that assumes them, from a new first location to the graph's initial location. Quantified axioms
and `:pattern` annotations are kept, as the Boogie route keeps triggers.

Check on 12 full-set programs that need only these: 10 SAFE, 2 UNSAFE, all as the Boogie route where it has a verdict;
the Boogie route times out on f_Examples_IrrelevantAxioms and f_Examples_TwoLoops, which the cfg route proves SAFE.

Exports: from here on the census and the verdicts use the writer's new exports (Strata-fork `cfg-export` d6138393,
2,598 of 2,631 programs export; the format is unchanged). Expressions without an SMT encoding are now `assume true`
or a havoc with `abstraction`, which the reader reports as unknown, never as a violation. The census of U6 alone was
stopped: the writer rewrites the exports in place for the tester fix (below), so there is one census after U7 and U6c.

## U7: datatypes

Native datatypes work, so there is no axiomatization:

- The reader declares `declare-datatype` and `declare-datatypes`, with parameters (`par`) and mutually recursive
  datatypes, through `Script.declareDatatypes`.
- The external solvers (`Scriptor`, `NonIncrementalScriptor`) send the declarations to the solver; before, they declared
  datatypes only in Ultimate's own symbol table. `HistoryRecordingScript` records them (`DeclarableDatatypes`), so each
  trace-check solver gets them too; all datatypes declared together are entered under each of their names (a missing
  second name of `Forest`/`RoseTree` gave a NullPointerException).
- The term parser of the solver bridge accepts `(as C S)` for a function that is not overloaded in its result, such as
  the constructor of a datatype without parameters: `((as MkBox Box) 5)` was rejected before.
- WOLF does not use MathSAT for datatypes (it has no `declare-datatype(s)`); Bitwuzla was already excluded.

Spike on the 62 full-set programs with datatypes that the Boogie route decides: 15 same verdicts, 0 opposite,
39 rejected and 7 unknown because of the tester spelling, 1 error (the NullPointerException, fixed afterwards: SAFE as
the Boogie route). The writer prints testers as `(is-C t)`, which is not SMT-LIB; `((_ is C) t)` is. Reported to the
writer session, which fixes it in Strata's SMT-LIB printer; the reader does not work around it.

## U6c: Ultimate exceptions

- `TransFormulaBuilder.constructTransFormulaFromTerm` turns a term into prenex normal form only to move a leading
  existential quantifier into auxiliary variables. It now keeps the term as it is when it is not in negation normal
  form (a quantifier under `not` or `=`: "need subterm in NNF", e_eb0342ece2, e_33ee6eb97c), and when the quantifier
  has no block because its variable does not occur (`(forall ((x Int)) (< x x))`: IndexOutOfBounds, e_f248238858,
  e_81792b323e). e_eb0342ece2 and e_33ee6eb97c are now SAFE as on the Boogie route; e_f248238858 and e_81792b323e
  (coverage) UNSAFE, as their tests expect. e_a4f144f9b1 is now rejected for its string literal, as on the Boogie route.
- An exception while the reader builds the ICFG is an error of Ultimate, so it is reported as `ExceptionOrErrorResult`,
  not as unsupported syntax.

## After U6, U7 and U6c: census and verdicts

Exports: Strata-fork `cfg-export` cc685205, which writes testers as `((_ is C) t)`; 2,599 of 2,631 programs export.
Ultimate: strata-cfg-reader f8ba9ae5fc. Two more changes were needed on the Ultimate side:

- Z3 (4.15) rejects `((_ is C) t)` as an ambiguous reference when the datatype of `C` has parameters and the file uses
  it at two sorts (28 files, e.g. e_4da831a6ca). The solver bridge asks the solver for its name before the first
  command with a tester, and writes testers as `(is-C t)` for Z3 only; other solvers get the SMT-LIB spelling.
- WOLF chose solvers that fail on the program (10 errors in the first verdict run). It now looks at everything a trace
  check sends: the trace, the axioms, the definitions of functions, all declared sorts and datatypes (also unused ones),
  and the parameter sorts of functions. MathSAT is not used for a quantifier in a definition (e_bcca28244b), a Bool
  parameter of a function, Bool as argument of any parametric sort (`(Foo Int Bool)`: "Higher-order compound types not
  supported"), or a datatype that no symbol uses (e_aea23ddaac). Bitwuzla is not used for `:pattern` annotations, which
  it does not parse, or for arrays as array index.

Census (reader only, 2,599 exported programs):

| | comparison (e9701aaeab) | now |
|---|---|---|
| accepted | 1,252 | 2,318 |
| full set accepted | 98 | 335 of 377 |
| coverage set accepted | 1,154 | 1,983 of 2,222 |
| rejected | 1,268 (+1 syntax error) | 281 |
| Ultimate exceptions | 4 (reported as unsupported) | 0 |

The 281 rejections are all constructs Ultimate does not support, each named with its range: 126 cover locations
(format version 2), 149 strings, 6 regular expressions.

Verdicts on the 335 accepted full-set programs (60 s, 4 at a time): SAFE 215, UNSAFE 93, UNKNOWN 17, TIMEOUT 10, no
errors.

- 214 are accepted by both routes: 199 same verdict (69 of 79 in the comparison), 0 opposite, 0 errors. Remaining
  differences:

  | cfg route | Boogie route | programs |
  |---|---|---|
  | SAFE | TIMEOUT | f_Examples_IrrelevantAxioms, f_Examples_TwoLoops, e_f62e7aa2a9, e_0f56940737, e_8450bc0fa7 |
  | SAFE / UNSAFE | ERROR | e_1293795706 (SAFE), e_ed1ac9f523 (UNSAFE) |
  | TIMEOUT | UNSAFE | e_0dd999a51d, e_4a99c8331e, e_a0e46c62f1, e_952460bc9a, e_ae8205385c, e_82a1fef297 |
  | UNKNOWN | UNSAFE | e_888e4b6459 |
  | UNKNOWN | SAFE | e_c88faf020b |

  The timeouts with datatypes are lemmas that fail only in a model of quantified rank axioms over a recursive datatype,
  e.g. e_0dd999a51d: `(not (forall ((xs IntList)) (=> rank axioms (=> (not ((_ is Nil) xs)) (< (rank xs) (rank xs))))))`.
  On this formula alone Z3 times out and cvc5 answers unknown; Strata reports unknown. Bringing quantified assumes into
  negation normal form first, as the Boogie route does, did not change this, so it is not done.
- 121 are accepted only by the cfg route (the Boogie route rejects them): SAFE 64, UNSAFE 38, UNKNOWN 15, TIMEOUT 4.
  The UNSAFE program e_dd52d4fe61 (two unconstrained sets of sets, `assert s = t`) was checked by hand.
- 32 of the 335 have edges with `abstraction` (all are calls replaced by the callee's contract): 16 SAFE, 13 UNKNOWN,
  3 UNSAFE. In each of the 3 UNSAFE programs the violated check is reached without an abstraction edge (checked on the
  graphs: f_StrataTest_Transform_CounterFixtures_AssumedAllocatesExactly, f_StrataTest_Transform_CounterFixtures_CFGLoop,
  e_f2926232ed).

Time on the 199 with the same verdict: cfg route 1,459 s (median 6.7 s), Boogie route 1,662 s (median 8.0 s, measured in
the comparison under another load, so only roughly comparable; load average here 6 to 13 on 8 cores).

## U8: cover locations (format version 2)

The reader reads version 2. A cover location becomes an error location with a `Check` of the new `Spec.COVER`, and
Automizer reports a `CoverResult` for it:

| run | verdict |
|---|---|
| reaches it without an edge with `abstraction` | covered (`CoverResult`, the cover location is reachable) |
| Ultimate proves it unreachable, or no edge leads to it (reported by the reader) | not covered (`CoverResult`, not reachable) |
| reaches it only through an edge with `abstraction`, or timeout | could not decide (`UnprovableResult`, timeout) |

Error locations keep their verdicts; covers only add their own. The toolchain summary counts a covered location as
correct and one that is not covered as incorrect, as `strata verify` fails such a cover; Automizer no longer reports that
all specifications hold if a cover location is unreachable. `ResultUtil.combineLocationResults` treats a cover location
as covered if one of its copies is.

Changed outside the reader: `Spec` (Library-UltimateModel), `CoverResult`, `ResultSummarizer`, `ResultUtil`
(Library-UltimateCore), `CegarLoopResultReporter` (TraceAbstraction).

Per goal against `strata verify` (Strata-fork binary; `--vcgen symexec` for the 10 programs with `cfg` bodies), on the
128 exports with cover locations (Strata-fork cfg-export 6bb8c8c8 and the later abstraction-mark change; 60 s, 4 at a
time, load average 17 to 22 on 8 cores):

| | Strata pass | Strata fail | Strata unknown |
|---|---|---|---|
| cover: Ultimate covered | 57 | 0 | 7 |
| cover: Ultimate not covered | 0 | 53 | 5 |
| cover: Ultimate could not decide / timeout | 0 | 0 | 4 / 6 |
| cover: program rejected (strings) | 8 | 7 | 3 |

- No cover gets the opposite verdict.
- Where Strata answers unknown and Ultimate decides, the Ultimate verdicts are right by inspection: e.g. the cover
  `i > 10` after `while (i < 10) i++` (e_21224e4744, e_dc73e633fc) is unreachable, Strata's loop invariant `i >= 0` is too
  weak; `x != y` with an axiom that `T` has one value (e_dc7aee6cac); `div(x, 0) == 1` with an axiom `div(x, 0) == 0`
  (e_f8cf5c26b7, a timeout in Strata); after the recursive call of e_32136308bd, whose contract is an abstraction, the
  cover is still unreachable, which carries over to the program.
- The two covers that no run reaches (e_c20daefc60, e_14bdd9887f) are not covered, as in Strata.
- The other goals of these programs (asserts, requires, lemmas): no opposite verdicts either. Strata names some goals
  differently from the export (`insertLoopInvAssert_...`, `$__callElimAssert_...`), so 14 are not matched by label; and
  e_d233fb8c87's `assert f(0) == 0` is violated (with `c`, `f` is `fun y => 1`), which Ultimate finds and Strata leaves
  unknown.
- 16 programs with covers also use strings or regular expressions and are now rejected for them.

Census after U8 (exports of Strata-fork cfg-export 3541c52d; rerun on the 128 files of version 2 and the 25 files that
changed since the last census, the others are unchanged and read the same way):

| | after U6c | after U8 |
|---|---|---|
| accepted | 2,318 | 2,428 |
| full set accepted | 335 of 377 | 355 of 377 |
| coverage set accepted | 1,983 of 2,222 | 2,073 of 2,222 |
| rejected | 281 | 171: 157 strings, 14 regular expressions |
| Ultimate exceptions | 0 | 0 |

Verdicts on the 355 accepted full-set programs (60 s, 4 at a time, load average 8 to 25 on 8 cores): SAFE 218, UNSAFE
110, UNKNOWN 16, TIMEOUT 11, no errors. For a program with covers this verdict combines its covers with its checks; the
covers are compared per goal above.

- The 335 of the previous run: all the same verdict but e_888e4b6459 (unknown before, a timeout now; one of the datatype
  lemmas). The 10 full-set programs whose lemmas lost their abstraction marks in 3541c52d keep their verdicts.
- 214 accepted by both routes: 199 same verdict, 0 opposite; the differences are those listed above (e_888e4b6459 now
  under TIMEOUT / UNSAFE).
- 20 new full-set programs, all with covers: UNSAFE 17 (at least one cover not covered or one check violated), SAFE 3.
- The 32 programs with `abstraction` edges: 16 SAFE, 13 UNKNOWN, 3 UNSAFE, as before.

Time on the 199 with the same verdict: cfg route 2,336 s (median 10.6 s), against 1,459 s in the previous run; the load
was about twice as high, other sessions were building Lean.

Re-export at Strata-fork cfg-export 083a1549 (recursive functions with a body and no per-constructor axioms are unfolded
on values, other edges that depend on them get `abstraction`): 49 files changed, all in the coverage set. All 49 are still
accepted. Verdicts before -> after (both runs at 55ce6e3e4f): 7 UNSAFE -> SAFE, 1 TIMEOUT -> SAFE, 16 UNSAFE -> UNKNOWN,
14 stay UNSAFE, 11 unchanged otherwise. Per goal against `strata verify`: no goal that Strata proves fails in Ultimate;
one goal that Strata fails was proved by Ultimate, e_6f75168fc9's lemma `lc`: the export evaluated the axiom
`sumTo(3) == 7` against the body of `sumTo` to `false`, while `strata verify` keeps `sumTo` uninterpreted. Strata-fork
cfg-export f24a1ca6 no longer unfolds axioms; with it e_6f75168fc9 is UNSAFE again (`lc` violated, as in Strata), so
the counts are 6 UNSAFE -> SAFE and 15 stay UNSAFE, with no opposite verdict.
