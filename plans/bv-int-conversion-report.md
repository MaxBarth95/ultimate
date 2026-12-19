# Report: conversions between bit-vectors and integers, after the solver-dialect fix

Branch `strata-cfg-reader`, 2026-12-19. Measured on commit `4cf5b1320f`.

## What changed

- `bv-int-conversion-solver-dialects` (`2322a5bda2`) makes the solver bridge send `bv2nat` and `(_ nat2bv n)` to each
  solver in its own spelling: Z3 and cvc5 get `bv2nat`/`int2bv`, MathSAT gets `ubv_to_int`/`to_bv`, and SMTInterpol
  gets `bv2nat`/`nat2bv`. Before, a term with `nat2bv` crashed Z3 and a term with `bv2nat` crashed MathSAT.
- The plugin merged that branch (`2bf2339630`) and removed its workaround (`4cf5b1320f`). The workaround,
  `BvIntConversions`, had replaced the conversions by formulas over single bits (`extract`, `ite`, `mod`).
- `Smt27Rewriter` still renames the SMT-LIB 2.7 symbols (`ubv_to_int`, `sbv_to_int`, `int_to_bv`, `int2bv`) to
  `bv2nat` and `nat2bv`. The solver-dialect fix reads every spelling back from solvers, but not in
  `TermParseUtils`, which the plugin uses.

## Measurements

Settings: `strata-Reach-Automizer_Default.epf` (strategy WOLF: MathSAT first for trace checks; Z3 with a 12 s timeout
for Hoare triple checks), `AutomizerStrata.xml`, `java -ea`, 300 s limit per run (90 s for the workaround runs). Times
are Ultimate's own `OverallTime`, without Java start-up.

| Graph | Bit-by-bit workaround | Solver-dialect fix |
|---|---|---|
| The 20 graphs of step 5 (examples, broken variants, hand-written; no conversions) | – | same verdicts on all 20; times unchanged without `-ea` |
| Probe (8 bit, 13 checks) | 5.1 s | 2.9 s, same verdicts |
| ProbeInt2bv, ProbeNat (Probe with `int2bv`, `bv2nat`) | failed: `int2bv` unknown to the parser, `bv2nat` unknown to MathSAT | 3.7 s and 6.3 s, all correct |
| Conv8 (the 13 8-bit checks below) | 9.1 s | **176.3 s**, same verdicts |
| `w32` alone | timeout | **proved in 0.5 s** |
| `w32s`, `w32bad`, `w64` alone | timeout | timeout |
| Conv (all 17 checks below) | timeout | timeout |

No run crashed because a solver did not know a conversion's name. A 64-bit run ended with "Received EOF" from MathSAT,
only because the 300 s limit stopped Ultimate while MathSAT was still working.

### The checks

`x` is `(_ BitVec 8)`, `y` is `(_ BitVec 32)`, `z` is `(_ BitVec 64)`, `n` is `Int`. Each check is an edge to an
error location; the formula is the negation of what should hold. V means violated, S means safe.

| Label | Formula of the error edge | Expected |
|---|---|---|
| u255 | `(not (<= (ubv_to_int x) 255))` | S |
| u254 | `(not (<= (ubv_to_int x) 254))` | V |
| s127 | `(not (<= (sbv_to_int x) 127))` | S |
| s126 | `(not (<= (sbv_to_int x) 126))` | V |
| sgeneg128 | `(not (>= (sbv_to_int x) (- 128)))` | S |
| sge0 | `(not (>= (sbv_to_int x) 0))` | V |
| wrap | `(not (= ((_ int_to_bv 8) (+ (ubv_to_int x) 256)) x))` | S |
| minus1 | `(not (= ((_ int_to_bv 8) (- 1)) (_ bv255 8)))` | S |
| sback | `(not (= ((_ int2bv 8) (sbv_to_int x)) x))` | S |
| oldname | `(not (= (bv2nat x) (ubv_to_int x)))` | S |
| neg | `(not (=> (bvslt x (_ bv0 8)) (= (sbv_to_int x) (- (ubv_to_int x) 256))))` | S |
| intbv | `(not (=> (and (>= n 0) (< n 256)) (= (ubv_to_int ((_ int_to_bv 8) n)) n)))` | S |
| intbvbad | `(not (=> (>= n 0) (= (ubv_to_int ((_ int_to_bv 8) n)) n)))` | V |
| w32 | `(not (= ((_ int_to_bv 32) (ubv_to_int y)) y))` | S |
| w32s | `(not (<= (sbv_to_int y) 2147483647))` | S |
| w32bad | `(not (< (ubv_to_int y) 4294967295))` | V |
| w64 | `(not (= ((_ int_to_bv 64) (sbv_to_int z)) z))` | S |

Conv8 has the first 13 checks, Conv all 17, and each `w…` graph one.

## Why Conv8 got slower

The time goes into Hoare triple checks, which use Z3 with a 12 s timeout. With the solvers' own conversions they take
7.7 s (valid) or hit the timeout (unknown), where the bit-by-bit formulas took milliseconds at 8 bits.

The solvers are slow on their own conversions even without Ultimate. This script takes Z3 4.15.4 13.5 s at width 8
and more than 60 s at width 32. cvc5 1.4.2 takes 12.8 s at width 8 and more than 60 s at width 32.

```
(set-logic ALL)
(declare-fun x () (_ BitVec 8))
(push 1)
(assert (not (= ((_ int2bv 8) (+ 256 (bv2nat x))) x)))
(check-sat)
(pop 1)
```

So the fix removes the crashes, but these formulas stay hard for every solver at 32 and 64 bits, with or without the
workaround. The bit-by-bit formulas are fast for Z3 at 8 bits, but MathSAT hangs on them at 32 bits, and WOLF asks
MathSAT first without a timeout.

## Open question

Which encoding should the plugin use for the conversions?

1. **Keep the solvers' own conversions (current state).** Simplest, and the 32-bit round trip is proved. Narrow
   conversions are slower: up to 12 s per Hoare triple check.
2. **Bit-by-bit formulas up to a width (e.g. 8 bits), the solvers' own conversions above it.** Fast at 8 bits, as
   before, and keeps the 32-bit gain. Costs a width threshold, and the workaround class comes back.
3. **Change the settings, not the encoding.** For example a strategy that asks Z3 before MathSAT, or that gives MathSAT
   a timeout. This would affect all checks of a run, not only those with conversions, so all verdicts must be checked
   again.

Not measured yet: other strategies than WOLF, a shorter Hoare triple timeout, real Strata programs that use
`bv32.toInt` and similar, and conversions inside assignments at 32 bits or more.
