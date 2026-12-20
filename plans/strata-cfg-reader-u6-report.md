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
