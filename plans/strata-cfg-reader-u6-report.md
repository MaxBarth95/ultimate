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
