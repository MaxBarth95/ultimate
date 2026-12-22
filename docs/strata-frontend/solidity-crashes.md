# Two Ultimate crashes found on Strata-Solidity programs

With the prelude pruned, 10 of the Solidity programs of `other-languages.md` ("Results: Solidity") made Ultimate
stop with an exception instead of a verdict. Both exceptions are bugs in Ultimate's general Boogie handling
(`Library-ModelCheckerUtils`), not in the exporter or the plugin: each has a plain Boogie reproducer. Both are fixed
there, minimally; the plugin is unchanged. Branch `strata-solidity-crashes`.

## 1. `No corresponding IProgramFunction for ($mapConst1 ...)`

**Programs:** `axiom_isolation`, `environment`, `forall_frame`, `loop_conditions`, `zero_defaults`.

**Where `$mapConst1` comes from.** The exporter writes Core's `mapConst<K>(v)` as an application of a
`{:const_array}` function, one per map type (`Export.lean`, `requireHelper`):

```
function {:const_array} $mapConst1($x: bool): [TypeTag]bool;
function {:const_array} $mapConst2($x: [TypeTag]bool): [TypeTag][TypeTag]bool;
```

Strata-Solidity's prelude has 0-ary functions with a constant map in the body, the type ancestry tables:

```
function ancestorsForAxiomIsolation () : Map TypeTag bool {
  (mapConst<TypeTag>(false))[AxiomIsolation_TypeTag:=true]
}
```

The exporter writes a 0-ary function with a body as a constant and an axiom:
`axiom ancestorsForAxiomIsolation == $mapConst1(false)[AxiomIsolation_TypeTag := true];`.

**Root cause.** `Boogie2SmtSymbolTable.declareFunction` defines a `{:const_array}` function with `define-fun` over
SMT's `const` (`(define-fun $mapConst1 ((x Bool)) (Array TypeTag Bool) ((as const (Array TypeTag Bool)) x))`).
Unlike a declared or an `{:smtdefined}` function, it did not register an `IProgramFunction` for it in the ICFG's
symbol table. Statements do not ask for one, which is why constant maps in procedure bodies worked
(`s37b_map_const`). The axioms do: `Boogie2SMT`'s constructor computes the variables and functions of the
conjunction of all axioms (`TermVarsFuns.computeTermVarsFuns`), which throws for a function symbol without a
program function. Plain Boogie reproducer (`regression/bpl/toolDirectives/ConstArrayInAxiom.bpl`):

```boogie
function { :const_array } constIntArray(value : int) returns ([int]int);
const zeros : [int]int;
axiom zeros == constIntArray(0);
procedure ULTIMATE.start(i : int) { assert zeros[i] == 0; }
```

**Fix.** Register a `ProgramFunction` for the defined function, as the `{:smtdefined}` branch does (3 lines). The
semantics do not change: the function is the same `define-fun`, so `$mapConst1(v)[k] == v` for every `k`. The
symbol table only uses program functions for lookups by function symbol; a lookup that used to return `null`
threw, so no program that ran before can behave differently.

## 2. `support for alternating quantifiers not yet implemented`

**Programs:** `argument_effects`, `fixed_arrays`, `incr_decr`, `memory_arrays`, `short_circuit`.

**The statement.** In all 5, it is the assignment in a procedure `<f>$post<i>` that Strata-Solidity generates for a
postcondition of a ghost function: it assigns the postcondition to the Boolean output.

```
procedure sum_counts$post0 (m : Map int int, result$out : int, out $result : bool) {
  ...
  $result := forall m : (Map int int) :: forall k : int :: forall v : int ::
               sum_counts$asFunction(m[k:=v]) == sum_counts$asFunction(m) - m[k] + v;
```

It comes from Strata-Solidity's translation; the exporter and the plugin pass it through unchanged, and no lambda
is involved.

**Root cause.** The ICFG builder's transition formula of the assignment is `$result' = (forall ...)`. With
"simple partial skolemization" (on by default), `Statements2TransFormula.skolemize` brings it into negation normal
form, `($result' && forall ...) || (!$result' && exists ...)`, and then into prenex normal form. It turned a leading
`exists` block into auxiliary variables and kept a leading `forall` block with all quantifiers, but threw for a
leading `exists` followed by further blocks. Whether the prefix is `forall exists` or `exists forall` depends on the
order of the equality's arguments, i.e. on details such as variable names: `r := (forall x :: g(x) == 0)` works,
`$result := (forall x :: g(x) == 0)` alone in a procedure throws (`regression/bpl/QuantifiedAssignment01.bpl`).
The same exception was finding 3 of the corpus evaluation (`assume forall y :: g(y); assume exists y :: !g(y)`,
`LIMITATIONS.md` §5.3).

**Fix.** For a leading `exists` block followed by more blocks, do what is done for a single block: replace the
variables of the leading `exists` block by fresh auxiliary variables, and keep the remaining blocks as quantifiers
in the formula. This is an equivalence: the auxiliary variables of a TransFormula are existentially quantified at
its outermost level, so `exists x. Q y. phi(x, y)` and the TransFormula with auxiliary variable `x'` and formula
`Q y. phi(x', y)` denote the same relation. Quantified transition formulas are nothing new downstream: a leading
`forall` block was always kept. The code path is reached only where Ultimate threw before, so no program that ran
before can behave differently.

**Why not a rejection in the plugin.** The task allowed refusing the construct up front. The fix in Ultimate is
small and equivalence-preserving, works on plain Boogie, and also covers the corpus programs of finding 3; a
rejection would have needed to predict the prenex normal form's quantifier order in the plugin.

## 3. Results

Measured on the `.pruned.core.st` files of `other-languages.md` with the step-15 tool copy (`UAutomizer-head15`,
which includes the FunctionInliner fix of `fix-function-inliner-args`), patched with the two changed classes;
`AutomizerBpl.epf`, 60 s. Under heavy load from parallel sessions, so times mean nothing. ERROR (a) and (b) are the
exceptions of §1 and §2.

| Program | Strata-Solidity | Before | After | After, all violations (`AutomizerBpl-Strata.epf`) |
|---|---|---|---|---|
| `axiom_isolation` | 3 failed | ERROR (a) | UNSAFE `ensures r == a + b + 1` | 3: `ensures r == a / b`, its divisor check, `ensures r == a + b + 1` |
| `environment` | 2 failed | ERROR (a) | UNSAFE `ensures ok` (`pay`) | 2: `ensures ok`, `ensures r` (`sameGas`) |
| `forall_frame` | verified | ERROR (a) | SAFE | SAFE |
| `loop_conditions` | 3 failed | ERROR (a) | UNSAFE `assert(a >= d)` | 3: `assert(k == 0)`, `assert(x == 2)`, `assert(a >= d)` |
| `zero_defaults` | 1 failed | ERROR (a) | UNSAFE `ensures r == 0` (`assigned`) | 1: the same |
| `argument_effects` | 3 failed | ERROR (b) | UNSAFE `ensures counts[0] == old(counts[0])` (`calls`) | 3: the postconditions of `emits`, `pays`, `calls` |
| `fixed_arrays` | inconclusive: `invariant slots.length == 0` unknown | ERROR (b) | UNSAFE at that invariant, after the constructor | 1: the same |
| `incr_decr` | 2 failed | ERROR (b) | UNSAFE `ensures counts[1] == old(counts[1]) + 1` | 2: that, `assert(k == 0)` |
| `memory_arrays` | 2 failed | ERROR (b) | UNSAFE `ensures items.length == old(items.length)` | 2: that, `assert(b[0] == 0)` |
| `short_circuit` | 1 failed | ERROR (b) | UNSAFE `ensures counts[who] == old(counts[who]) + 1` (`bumpIfPositive`) | 1: the same |

Totals for the 10: before 10 ERROR; after 1 SAFE, 9 UNSAFE, 0 rejected, 0 UNKNOWN, 0 TIMEOUT, 0 ERROR. With the
pruned prelude, Solidity now stands at 5 SAFE, 15 UNSAFE, 2 TIMEOUT, 0 ERROR, 34 rejected, 1 syntax error.

**Soundness.** Every verdict agrees with Strata-Solidity. In the mode that reports all violations, the violated
assertions of each program are exactly the ones Strata-Solidity reports as failed (mapped through the Core
assertion to the postcondition or `assert` of the source; Strata-Solidity's labels are not unique, e.g.
`assert(1137)` names both the divisor check and the postcondition of `ratio`). The one verdict Strata does not
reach is `fixed_arrays`: the contract invariant `slots.length == 0` is false after the constructor, because a
`uint256[3]` has length 3; the source says so ("The invariant is false at deployment ... so it must not pass"),
and Strata leaves it unknown.

**Strata corpus.** The three corpus programs that hit the alternating-quantifier exception (eval finding 3,
`results.csv`, `lambda_eval.csv`) now get verdicts:

| Program | `strata verify` | Before | After |
|---|---|---|---|
| `EqualitySimplification.lean#21` | all pass | ERROR | SAFE |
| `EqualitySimplification.lean#29` | 3 fail, `lifted` unknown | ERROR | UNSAFE `lifted`: `forall x :: exists y :: 1 < 0 \|\| h(x, y)` is false for `h` false everywhere |
| `EqualitySimplification.lean#30` | 1 fail, 4 unknown | ERROR | UNSAFE `inLambda`: `holds(fun x => exists y :: 1 < 0 && g(y))` is `holds` of the constant false function, which `holds` may map to false |

## 4. Tests

| File | Expected | Before | After |
|---|---|---|---|
| `regression/bpl/toolDirectives/ConstArrayInAxiom.bpl` | Safe | ERROR (a) | SAFE |
| `regression/bpl/toolDirectives/ConstArrayInAxiomWrong.bpl` | Unsafe | ERROR (a) | UNSAFE |
| `regression/bpl/QuantifiedAssignment01.bpl` | Safe | ERROR (b) | SAFE |
| `regression/bpl/QuantifiedAssignment02.bpl` | Unsafe | ERROR (b) | UNSAFE |
| `regression/strata/sol_mapconst_axiom.core.st` | Safe | ERROR (a) | SAFE |
| `regression/strata/sol_mapconst_axiom_wrong.core.st` | Unsafe | ERROR (a) | UNSAFE |
| `regression/strata/sol_quantified_result.core.st` | Safe | ERROR (b) | SAFE |
| `regression/strata/sol_quantified_result_wrong.core.st` | Unsafe | ERROR (b) | UNSAFE |

Whether the alternation appears depends on the order of the equality's arguments, which changed with the names
and the surrounding statements in our attempts: `$result := forall ...` alone in a procedure crashed, the same
assignment followed by `assert`s in the same procedure did not. The Core test therefore keeps the assignment alone
in `P` and asserts in a caller, through `P`'s postcondition; it crashes before the fix.

Whole `regression/strata` folder (`AutomizerBpl.epf`, 60 s), base tool copy versus patched:
135 files (131 plus the 4 new ones). Base: 131 of 135 as expected; the 4 failures are the 4 new `sol_*` tests (ERROR). Patched: 135 of 135
as expected (verdict and `//#Result:` lines). No other file changed its verdict.

Whole `regression/bpl` folder (`AutomizerBpl-nestedInterpolants.epf`, 60 s), base versus patched:
131 files (127 plus the 4 new ones). The only files whose result changed are the 4 new ones:
`ConstArrayInAxiom.bpl` ERROR → SAFE, `ConstArrayInAxiomWrong.bpl` ERROR → UNSAFE, `QuantifiedAssignment02.bpl`
ERROR → UNSAFE, and `QuantifiedAssignment01.bpl` ERROR → ERROR with a different exception (below). The same 5 files
fail before and after: `BugLiveVariables03-Safe`, `BugLiveVariables04-Safe` (`unknown symbol`),
`RequiresOldVarEquality` (UNSAFE, known), `toolDirectives/ConstArray` (SMTInterpol, in `.testignore`),
`Overapproximation` (unknown). With the folder's other settings (`-forwardPredicates`, `-FPandBP`, z3) and with
`PdrAutomizerBpl`, the 4 new files give their expected verdict, except `QuantifiedAssignment01.bpl` with
`PdrAutomizerBpl` (the same SMTInterpol exception).

**SMTInterpol and quantified transition formulas.** With SMTInterpol's Craig interpolation
(`-nestedInterpolants`, `PdrAutomizerBpl`), the safe `QuantifiedAssignment01.bpl` now reaches interpolation and
SMTInterpol's own interpolant checker throws (`AssertionError` in `InterpolantChecker.checkInductivity`): no
verdict, not a wrong one. It is not caused by the new encoding: the same transition formula written by hand
(`havoc r, sk; assume (forall x :: (r && g(x) == 0) || (!r && g(sk) != 0));`, only a `forall`, so the old code
path) throws the same on the base tool, and z3 proves it. `regression/bpl/.testignore` lists the two
configurations, as `toolDirectives/.testignore` does for `ConstArray.bpl` and SMTInterpol. Fixed in task H (branch
`strata-ultimate-bugfixes`): the interpolant was right, the checker did not know the definitions of SMTInterpol's
`@AUX` functions; the entries are removed.

## 5. Not fixed

- Strata-Solidity's labels are not unique (`assert(1137)` twice in `axiom_isolation`); a counterexample names the
  line, which tells them apart.
- SMTInterpol's Craig interpolation on quantified transition formulas (above). The Strata settings use z3.
- Whether a quantified transition formula is decided depends on the solver; quantifier alternation inside a
  statement can make a trace check return UNKNOWN. None of the programs above did.
- The remaining Solidity gaps are unchanged: 34 rejected for the frame condition's datatype quantifier, 2 timeouts,
  1 syntax error (`other-languages.md`).
