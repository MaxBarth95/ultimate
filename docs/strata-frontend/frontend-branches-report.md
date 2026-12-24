# Report: making Strata's front ends reach Ultimate

22 December 2026. Branch `strata-frontends-merged` (based on `strata-lambdas`, `188318020d`). Not pushed.

## Summary

Strata translates other languages (Python, Laurel, Solidity, Java) into Strata Core, and Ultimate can read Strata Core
(steps 0-15). On 20-21 December we measured how far such programs get: almost nowhere. Ultimate rejected every
Solidity, Laurel and Python program, mostly because of the large preludes the front ends emit, of which a program uses
a small part (`python.md`, `other-languages.md`). Six changes followed, each on its own branch (A-F), and were merged.

What they bring, on the 142 Core files the front ends write (as written, not pruned by hand):

| Language | Programs with a verdict before | after |
|---|---|---|
| Solidity (57) | 0 | **43** (18 SAFE, 25 UNSAFE) |
| Laurel (18) | 0 | **16** (9 SAFE, 5 UNSAFE, 2 UNKNOWN) |
| Java (14) | 10 | 10 (unchanged; Java needed no plugin change) |
| Python (53) | 0 | 0 (one remaining blocker, being worked on) |

No verdict is opposite to Strata's own. Along the way, the work found and fixed four soundness or crash bugs in Ultimate
itself, three of them in code that is not specific to Strata.

## Where we started

The plugin (`trunk/source/StrataCoreParser`) runs the exporter `strataToBoogie`, parses the Boogie it writes, and
rejects whatever Ultimate cannot verify soundly (`LIMITATIONS.md`). Its rule was all-or-nothing: one unsupported
declaration anywhere rejected the whole program. The front ends' preludes have hundreds of declarations (Python 553,
Solidity about 580, Laurel about 420), with strings, polymorphism, datatype quantifiers and recursive functions in them,
so a three-line program was rejected for code it never touches. Behind that came real gaps: axioms after procedures
(Python), frame conditions quantifying over datatypes (every state-changing Solidity function), two Ultimate crashes,
and loops that Ultimate could not prove although they carry invariants.

## The changes

Each change went through the same procedure: a plan in `plans/`, an argument why it cannot produce a wrong SAFE or a
wrong UNSAFE, regression tests with a safe and a wrong twin, the whole regression folder run before and after, and
every new verdict compared with Strata's.

### A. Check only what the program reaches (`strata-prune-quantifiers`, `pruning.md`)

- **Problem.** Unused prelude declarations made the plugin reject programs; 34 Solidity programs were also rejected for
  their frame condition `forall o : Composite, f : Field :: ...` inside a function body.
- **Change.** `StrataReachability` removes declarations no checked procedure reaches (following calls, functions,
  types, contracts, and axioms that mention anything kept). `StrataDatatypeQuantifiers` splits a quantifier over a
  datatype into its constructors where the result is exact. `StrataFunctionInliner` inlines functions whose body
  quantifies over a datatype, so the existing polarity rule judges each use on its own; this is what unblocks the
  Solidity frame conditions.
- **Soundness.** Procedures with checks are never removed. A removed axiom shares no symbol with what is kept, so it
  cannot change a verdict, provided the removed axioms are consistent; the plugin reports an INFO result whenever it
  removes one (Strata's `--remove-irrelevant-axioms` makes the same assumption). A first version of the quantifier
  split was not exact and gave a wrong UNSAFE in testing; it was narrowed before commit.
- **Effect alone.** Past the plugin: Solidity 0 → 53 of 57, Laurel 0 → 13 of 18. With a verdict: Solidity 16 (35
  more were stopped by the crash that D fixes), Laurel 12.

### B. Over-approximate instead of reject, with a flag (`strata-overapprox`, `OVERAPPROX.md`)

- **Problem.** Strings, `rec` functions applied to symbolic arguments, and axioms with datatype quantifiers have no
  exact encoding in Ultimate; Python's `Any` encoding uses all three on every operator.
- **Change.** `StrataOverapproximator` makes strings an uninterpreted sort (distinct literals stay distinct), leaves
  symbolic `rec` applications uninterpreted, and drops (or optionally keeps) datatype axioms. Every place a counterexample
  could depend on this gets a hidden marker; a counterexample through a marker is reported as UNKNOWN with the reason
  ("overapproximation of string operation Str.Length at line N"). Regular expressions, sets, sequences and polymorphism
  stay rejected. New settings: "Over-approximate unsupported constructs" (on) and "Datatype quantifiers in axioms"
  (DROP/KEEP).
- **Soundness.** Every change keeps all real executions, so SAFE stays correct; UNSAFE only for a counterexample that
  touches nothing over-approximated. This is an argument, not a proof, like the other claims in `LIMITATIONS.md`.
- **Effect alone.** Laurel's string programs get verdicts (rejected 7 → 3); Python 2 SAFE; together with C, Python
  would reach 14 SAFE and 14 UNKNOWN on the hand-pruned files.

### C. Give late axioms Strata's scope (`strata-late-axioms`, `AXIOM-SCOPE.md`)

- **Problem.** In Strata an axiom holds only for declarations after it; in Boogie everywhere. The plugin rejected any
  axiom after a procedure, which hit 47 of 49 Python programs.
- **Change.** `StrataAxiomScope` encodes Strata's rule exactly: such an axiom becomes `axiom g ==> F` with a fresh
  constant `g`, and every later procedure starts with a hidden `assume g`. Only a call from an earlier procedure into a
  later body across such an axiom is still rejected.
- **Soundness.** An earlier procedure never assumes `g`, so for it the axiom says nothing, even if it is `false`.
- **Effect alone.** On Strata's own test corpus, 48 rejected programs → 20 UNSAFE, 4 SAFE, 1 ERROR, 23 rejected for
  other reasons. Two SAFE verdicts differ from Strata's command line; both are cases where Strata omits a `rec`
  definition and its own test file documents the property as holding.

### D. Fix two Ultimate crashes (`strata-solidity-crashes`, `solidity-crashes.md`)

- **Problem.** Ten Solidity programs crashed Ultimate: constant maps in axioms (`No corresponding IProgramFunction for
  $mapConst1`) and assignments of a quantified formula (`support for alternating quantifiers not yet implemented`).
- **Change.** Both are bugs in Ultimate's general Boogie handling (`Library-ModelCheckerUtils`), each reproducible with a
  two-line plain Boogie program, fixed in 9 lines: register `{:const_array}` functions as program functions; Skolemize
  the leading `exists` block of an alternating quantifier as is already done for a single block.
- **Soundness.** The function definition is unchanged; the Skolemized formula is equivalent.
- **Effect alone.** The 10 programs: 10 ERROR → 1 SAFE, 9 UNSAFE, the violated assertions exactly Strata's failing
  ones. In the merged branch this also unblocks most of the Solidity programs that A makes reachable.

### E. Use loop invariants (`strata-loop-invariants`, `LOOP-INVARIANTS.md`)

- **Problem.** Four small loops with invariants timed out even at 300 s. Ultimate only checks Boogie loop invariants;
  it never uses them to find a proof.
- **Findings.** Three of the four are a settings problem: with trace refinement strategy CAMEL they are proved without
  any change. Only `GaussianSum` (invariant `s == i*(i+1)/2`) needs its invariant.
- **Change.** Optional setting "Cut loops at their invariants" (off by default): `StrataLoopCutter` verifies each loop
  Boogie-style (check the invariant on entry, continue from an arbitrary state satisfying it, check it after one
  iteration). A counterexample through the cut is reported as UNKNOWN, so a too-weak invariant cannot cause a wrong
  UNSAFE. Settings file `regression/strata/loopcut/AutomizerBpl-CutLoops.epf`.
- **Effect alone.** All four become SAFE (`GaussianSum` needs about 124 s under load).

### F. Fix wrong UNSAFE from datatype terms (`strata-datatype-terms`, `datatype-terms.md`)

- **Problem (found by A).** A quantifier over an ordinary type whose body builds a datatype value from the bound
  variable got its datatype facts only as a guard, which a model can make false. Ultimate reported UNSAFE on programs
  Strata verifies, e.g. `assert exists v:int :: Point..x(MkPoint(v,0)) == a`. This was in the step-15 plugin already.
- **Change.** `StrataDatatypeTerms` evaluates selectors, testers and constructor equalities on constructor terms where
  that makes the formula exact; whatever still needs facts is judged by the polarity rule, now extended to these
  quantifiers, or rejected (lambda bodies with datatype terms, function values with a datatype result).
- **Soundness.** Every rewrite holds in Strata's term algebra; the rest is rejected in the dangerous polarity.
- **Effect alone.** No accepted corpus or front-end program is newly rejected; three corpus programs change Boogie and
  stay SAFE.

## Combined result

Merging needed only small conflict resolutions (the hook order in `StrataCoreSource`, fields in
`StrataSupportChecker`, the preference list) and four regression tests whose meaning one branch changed for another
(`combined.md`). The plugin's order is now: pruning (A) → datatype terms (F) → support check with over-approximation
(B) → lambdas → axiom scope (C) → optional loop cut (E); D is in Ultimate's core.

- **Regression tests.** 182 files in `regression/strata` and 12 in `regression/strata/loopcut`, all as expected
  (before: 131). The six branches added about 75 test files, plain Boogie and settings files included.
- **Front ends** (table in the summary; per program in `eval/frontends-combined.csv`):
  - Of the 34 SAFE, 33 are programs Strata verifies; one is inconclusive in Strata.
  - Of the 33 UNSAFE, 30 are at checks Strata fails; the other three are real violations Strata leaves unknown or
    inconclusive (for example Solidity `fixed_arrays`: an invariant `slots.length == 0` on a `uint256[3]`).
  - 8 TIMEOUT: five are loops with invariants, which E's cut (off in these settings) proves.
  - 5 ERROR, all Solidity: four are really timeouts that Ultimate reports as an SMT error, one is z3 running out of
    its 1 GB memory limit.
  - 4 still rejected: three Solidity programs whose caller assumes a callee's frame condition, one Laurel program with
    a polymorphic procedure.

## Bugs found in Ultimate along the way

| Bug | Effect | Status |
|---|---|---|
| `FunctionInliner` substitutes arguments one by one (`lt(y, x)` became `y < y`), plus two scoping bugs | wrong SAFE and wrong UNSAFE on plain Boogie | fixed, branch `fix-function-inliner-args` (pushed to origin), based on upstream `dev`; not in this branch, but in the Automizer copy all measurements used |
| `{:const_array}` functions not registered as program functions | crash | fixed (D) |
| alternating quantifier starting with `exists` | crash | fixed (D) |
| datatype terms of bound variables of another type | wrong UNSAFE (Strata plugin) | fixed (F) |
| toolchain timeout kills z3, then `Not enough levels on assertion stack` | timeout reported as ERROR | fixed (H): `Scriptor` counts a pop only once z3 confirmed it; a timeout now ends as Ultimate's timeout result |
| `AssertionError: NNF required for sound overapproximation` in `QuantifierOverapproximator` | crash on some Python programs, depends on timing | fixed (H): only `and`/`or` are descended, a literal with a quantifier is replaced as a whole; `test_bool_or` is SAFE |
| SMTInterpol's interpolant check throws on a quantified assignment | no verdict with SMTInterpol settings | fixed (H): the checker did not know SMTInterpol's `@AUX` definitions, the interpolant was right; `.testignore` entries removed |
| with "stop after first violation", a counterexample through an over-approximation stops the analysis | a real violation found later is reported as UNKNOWN | fixed (H): an over-approximated counterexample does not stop the analysis; loop-cut workaround removed |
| `StrataBacktranslator` throws on a generated assert without attributes | crash for future generated code | fixed (H) |

## What remains

- **Python.** All 49 programs stop at the prelude's `List_map` and `List_filter`, `rec` functions with a
  function-typed parameter that Strata's termination lemmas keep reachable (`combined.md`). Session G is working on
  this on branch `strata-rec-function-params`. Even then, every Python program depends on over-approximated parts, so
  it can be SAFE or UNKNOWN but not UNSAFE, and many time out on formulas with hundreds of conjuncts.
- **Settings.** CAMEL as the default trace refinement for Strata programs looks promising (three of four loop
  timeouts) but is not measured on the regression folder.
- **Java.** Needs no plugin change; jverify must move to a Strata from after the August Core syntax change. 7 of its
  21 examples emit no user code at all.
- **Solidity.** Three programs where a caller assumes a callee's frame condition.

## How much to trust this

- All runs used patched copies of a built Automizer (classes compiled with javac and patched into the jars), not a
  full Tycho build; the JUnit regression suites were not run.
- The machine was shared and often heavily loaded (load average up to 40 on 8 cores), so timings and some TIMEOUTs are
  unreliable; every TIMEOUT and ERROR was rerun once. Runs that spanned a laptop standby were rerun.
- The soundness arguments are arguments, written down in each branch's doc, not machine-checked proofs. Pruning assumes
  that the axioms it removes are consistent and says so with an INFO result.
- "Agrees with Strata" compares with Strata's own verdict on the same Core file, which is itself sometimes wrong or
  inconclusive; every disagreement above was checked by hand.

## Branches

| Task | Branch | Head |
|---|---|---|
| A | `strata-prune-quantifiers` | `d77639dad4` |
| B | `strata-overapprox` | `3c4d327ce4` |
| C | `strata-late-axioms` | `d38f76b2c2` |
| D | `strata-solidity-crashes` | `54d0468f39` |
| E | `strata-loop-invariants` | `c45ae4261d` |
| F | `strata-datatype-terms` | `ededd6fc2e` |
| merged | `strata-frontends-merged` | this commit |
| FunctionInliner | `fix-function-inliner-args` | `151b580a26` (pushed) |

## Update 2026-12-24: `strata-frontends-combined`

The Boogie route now lives on `strata-frontends-combined`, which contains all branches above and tasks G and H. The CFG
route stays on its own branch, `strata-cfg-reader`. Merged on this day:

- `dev` (`c37ba3cb27`, array elimination);
- the six `BvIntConversion-*.bpl` regression programs of `bv-int-conversion-solver-dialects`;
- `492ab9b383`: z3 for the ICFG gets a soft memory limit of 1 GB and a hard limit of 2 GB.

Tested on the merged branch:

- The full build succeeds; the 71 golden tests of the exporter pass.
- Regression programs (`regression/strata` with its 3 settings, `loopcut`, selected `regression/bpl` files), 60 s, with
  assertions (`-ea`): 648 of 650 runs as expected. The 2 others are timeouts of `LoopSimple` (`AutomizerBpl.epf` and
  `AutomizerBpl-Strata.epf`). A build from before the merge times out on both as well. Without `-ea` both are SAFE
  in about 10 s. With `-ea` and 300 s, z3 runs out of memory, before the merge (tested with `AutomizerBpl.epf`) and after.
- JUnit: 10 failures in the solver bridge, simplification and quantifier elimination tests. In reruns they either also
  fail with the classes of `dev`, or pass on the merged code (timeouts under load, one flaky Bitwuzla test).
- Solidity `b2_counter` is still an error: z3 quits after about 10 s of trace abstraction, also with the new limits.
