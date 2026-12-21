# Other languages through Strata: Solidity and Java to Ultimate

Status, 21 December 2026: measured, report only. The pipeline is unchanged except for a measurement aid for Java
(`eval/core_named_ops.py`, below). Python and Laurel are in `python.md`; this report uses the same driver and stages.

## Question and answer

Can Ultimate verify a Solidity contract or a Java program by going through Strata, `program → Strata Core → Ultimate`?
Tested with [Strata-Solidity](https://github.com/strata-org/Strata-Solidity) and
[jverify](https://github.com/strata-org/jverify), each on handwritten safe/unsafe pairs and on the front end's own tests.

- **Solidity: the Core reaches Ultimate, but its prelude and its heap frame conditions block it.** Strata-Solidity's
  Strata is recent enough that our exporter reads its Core directly: 56 of 57 Core files parse, type-check and export.
  As written, Ultimate rejects all of them, for prelude declarations they do not use (strings, a datatype with type
  parameters). With the prelude pruned to what each program reaches, Ultimate decides 10 of 57: 4 SAFE and 6 UNSAFE,
  all agreeing with Strata-Solidity, one of them (`loop_unsafe`) where Strata is inconclusive. 34 are rejected for one
  construct: the frame condition every state-changing function gets, a `forall` over `Composite` and `Field` (Solidity's
  heap model) in a function body. 10 make Ultimate stop with an internal error, 2 time out.
- **Java: jverify's Core is the cleanest of all front ends, but jverify's Strata is too old.** Every jverify branch pins
  a Strata from before 3 August 2026, when Core's concrete syntax changed from infix operators (`x >= -128`) to named
  ones (`int.ge(x, int.neg(128))`). Our exporter reads only the new syntax, and current Strata cannot read jverify's
  Laurel either (binary Ion or text). With a small rewrite of the old Core syntax into the new one
  (`eval/core_named_ops.py`, measurement only), 12 of the 14 Core files jverify writes read back and export, and
  **Ultimate rejects nothing**: jverify models Java's integers as `int` with range constraints and has a prelude of 41
  small declarations, none of which the plugin refuses. Of the 6 handwritten programs, Ultimate decides 5 as jverify does
  (2 SAFE, 3 UNSAFE including an integer overflow), and the loop with invariants times out at 60 s. Of jverify's own 21 examples, only 8 produce Core at all, and in 7 of those jverify's Laurel contains none of
  the user's code (below), so Ultimate's SAFE says nothing about them.

So for both languages the plugin is close: Java needs no plugin work, only a jverify that pins a current Strata;
Solidity needs the pruning of unused prelude declarations (also the main Laurel result of `python.md`) and support for
the heap frame quantifier.

## Setup

Both front ends pin their own Strata, so each needs its own Strata build (about 30 to 60 minutes each).

```
# Strata-Solidity 87df510 (Strata d1fc3a08, Lean 4.31) and solc (0.8.39 static binary from binaries.soliditylang.org)
git clone --recurse-submodules https://github.com/strata-org/Strata-Solidity && cd Strata-Solidity
lake build strataSolidity

# jverify 6e0357ed (Strata 24b8f04e, Lean 4.29.1); needs JDK 25 (toolchain of the root project) and JDK 17
git clone --recurse-submodules https://github.com/strata-org/jverify && cd jverify
JAVA_HOME=<jdk25> ./gradlew -Porg.gradle.java.installations.paths=<jdk25>,<jdk17> :verifier:installDist
(cd Strata/StrataCLI && lake build)
# the classpath jverify's examples need (jqwik, Jackson, jverify's library), from Gradle:
#   sourceSets.test.compileClasspath.asPath of project :examples
```

Ultimate: a copy of UAutomizer-linux with the StrataCoreParser of this branch (step 15, lambdas) and the
`FunctionInliner` fix of branch `fix-function-inliner-args` (`python.md`), so that bug cannot give a wrong verdict here.
`strataToBoogie` of step 13; Strata-CLI 0534f77 (Strata f4cb7326) for the reparse check.

### Running it

`eval/frontends.sh` with `STRATA_SOLIDITY`, `JVERIFY`, `JVERIFY_JAVA` and `JVERIFY_CLASSPATH` set (see its header), solc on
`PATH`, and `--list eval/frontends/other-languages.txt` (or the `solidity:`/`java:` lines of it). Results:
`eval/frontends-solidity.csv`, `eval/frontends-java.csv`.

How the driver gets the Core and Strata's verdict:

- **Solidity:** `strataSolidity --verbose --timeout=10 file.sol` prints the Core program (Laurel's translation, before
  any Core phase) between `==== Core Program ====` and `==== Verification Results ====`, then verifies. The fixture's
  `<name>.flags` is added as Strata-Solidity's test runner does.
- **Java:** jverify runs twice: once normally for its verdict (`Found <n> errors`, `Verified/Failed/Skipped methods`),
  once with `--emit-laurel`. The emitted Laurel (text Ion) is converted to binary Ion, which is what jverify itself pipes
  to Strata, and given to `strata laurelAnalyzeBinary --keep-all-files` of jverify's Strata. The translated program
  `<prefix>.16.Core.core.st` is then rewritten into current Core syntax by `core_named_ops.py`.

### Programs

| Set | Programs |
|---|---|
| `frontends/solidity/*.sol` | 6 handwritten: a branch (`max`), a state variable with `old()` (`counter`), a loop with an invariant, each safe and unsafe |
| Strata-Solidity `test/examples/*.sol` | its 53 golden tests (expected results in `test/expected/`) |
| `frontends/java/*.java` | 6 handwritten: a branch, a loop with invariants, an integer overflow, each safe and unsafe |
| jverify `examples/src/test/java/.../examples/*.java` | its 21 examples |
| `frontends/empty/empty.sol`, `Empty.java` | empty programs: the front end's prelude, for the pruning experiment |

## Results: Solidity

| Stage | Programs |
|---|---|
| Strata-Solidity's verdict | 59: 27 verified, 25 with failures, 5 inconclusive, 2 translation errors |
| … agrees with Strata-Solidity's golden files | all 51 golden tests with a verdict; the 2 translation errors are the expected ones (`operand_order`, `storage_references`) |
| Core printed | 57 |
| reads back in our Strata (f4cb7326) and exports | 56 |
| Ultimate, as written | 56 rejected (prelude), 1 syntax error |
| Ultimate, prelude pruned | 4 SAFE, 6 UNSAFE, 2 TIMEOUT, 10 ERROR, 34 rejected, 1 syntax error |

The one Core that does not read back, `external_calls`, declares a local variable named `||`
(`var || : bool := $cndtn_15;`): a printing problem on Strata-Solidity's side.

**As written.** Strata-Solidity's prelude has 580 declarations (`empty.sol`). Every program is rejected for two of them
that no program uses: string operations (`Str.Le`, `Str.Lt`, type `string`) and the datatype `$MapEntry` with type
parameters. Some programs are rejected for more (the frame quantifier below).

**Prelude pruned** (as in `python.md`: each program keeps the declarations its own declarations reach, 6 to 527 of
584 to 1094).

Decided, all in agreement with Strata-Solidity. Each UNSAFE names a Core assertion that comes from the source
assertion Strata-Solidity reports as failing:

| Program | Strata-Solidity | Ultimate |
|---|---|---|
| `max_safe` (handwritten) | verified | SAFE |
| `max_unsafe` (handwritten) | 1 failed: `ensures r >= a && r >= b` | UNSAFE at that postcondition |
| `loop_unsafe` (handwritten) | inconclusive (1 unknown) | **UNSAFE** at the postcondition `s == 2 * n + 1` |
| `do_while_break`, `modern_types`, `subdenomination` | verified | SAFE |
| `constant_bits` | 1 failed: `assert(y >= x)` | UNSAFE at it |
| `counterexample_models` | 1 failed: `ensures allow[b][1] == 0` | UNSAFE at it |
| `integer_semantics` | 2 failed | UNSAFE at one of them, `assert(s == v)` |
| `tuple_declarations` | 1 failed: `ensures balances[to] == old(balances[to])` | UNSAFE at it |

Ultimate stops at the first violation; it does not list all failing assertions (the setting
`AutomizerBpl-Strata.epf` of `evaluation.md` would).

Timeouts (60 s): `loop_safe` (handwritten; Strata verifies it) and `control_flow`.
Both time out also with 300 s.

Rejected, 34 programs, all for the same construct: **the frame condition of a state-changing function**. Every
function that writes contract state gets a postcondition, and a function `<f>$post<i>$asFunction` for it, of the form

```
forall $modifies_obj : Composite :: forall $modifies_fld : Field ::
  (if allocated($modifies_obj) && $modifies_obj != self then
     readField($heap, $modifies_obj, $modifies_fld) == readField($heap$out, $modifies_obj, $modifies_fld) else true)
```

The plugin refuses a `forall` over a datatype (`Composite`, `Field`) in a function body, because Ultimate expands the
body in formulas of either polarity and the exporter's datatype facts cover only the terms the program mentions
(LIMITATIONS.md). That is every contract with a state variable it writes, down to the handwritten `counter_safe`
(`x = x + 1`). Supporting it, for example by treating `Composite` and `Field` as uninterpreted sorts where only equality
is used, would unblock all 34 at once.

Errors, 10 programs: Ultimate stops with an exception, no verdict.

| Exception | Programs |
|---|---|
| `UnsupportedOperationException: support for alternating quantifiers not yet implemented` (`Statements2TransFormula.skolemize`) | 5: `argument_effects`, `fixed_arrays`, `incr_decr`, `memory_arrays`, `short_circuit` |
| `AssertionError: No corresponding IProgramFunction for ($mapConst1 Bool (Array TypeTag Bool))` (`TermVarsFuns.computeTermVarsProc`) | 5: `axiom_isolation`, `environment`, `forall_frame`, `loop_conditions`, `zero_defaults` |

The first is a statement with a `forall`/`exists` alternation that Ultimate's transition-formula builder cannot handle;
the plugin should refuse it up front instead. The second is a constant map (`mapConst`) that reaches the SMT level
without being declared as a program function: a gap between the exporter's and the plugin's handling of `mapConst`.
Both are on Ultimate's side; neither gives a wrong verdict.

Both are fixed in Ultimate on branch `strata-solidity-crashes` (`solidity-crashes.md`): the 10 programs now give
1 SAFE and 9 UNSAFE, each in agreement with Strata-Solidity.

## Results: Java

| Stage | Programs |
|---|---|
| jverify's verdict | 27: 10 verified, 13 with errors, 3 do not compile, 1 javac crash |
| Core printed | 14: the 6 handwritten and 8 examples |
| converted Core reads back and exports | 12 |
| Ultimate (as written; pruning changes nothing) | 7 SAFE, 3 UNSAFE, 2 TIMEOUT, 2 syntax error |

The 13 programs without Core:

| Why | Programs |
|---|---|
| unsupported by jverify: arrays (`int[]`, `String[]`, enum arrays), type parameters, `copyPrecondition`, contract blocks it does not recognise | 7: `BinarySearch`, `BinarySearchProperty`, `MinimumPricePercentage`, `Order`, `PurenessAndMutability`, `RuntimePreconditionExample`, `UserProfile` |
| unsupported by jverify's Strata: "constrained return types on functions are not yet supported" | 2: `Fibonacci`, `SumCache` |
| do not compile: generated jqwik tests and a test-engine class that are not in the example classpath | 3: `AbsPropertyGenerated`, `BinarySearchPropertyGenerated`, `SourceContract` |
| javac crashes in jverify's plugin (`ClientCodeException: java.lang.AssertionError`) | 1: `ProcessRangesIfAble` |

Handwritten programs, all in agreement:

| Program | jverify | Ultimate |
|---|---|---|
| `MaxSafe` | verified | SAFE |
| `MaxUnsafe` | 1 error | UNSAFE at the postcondition |
| `OverflowSafe` (`a + 1` under `a < Integer.MAX_VALUE`) | verified | SAFE |
| `OverflowUnsafe` (`a + 1`, no precondition) | 1 error | UNSAFE: the result's `int32` range postcondition |
| `LoopSafe` (loop with invariants) | verified | TIMEOUT (60 s) |
| `LoopUnsafe` | 1 error | UNSAFE at the postcondition |

Of the examples with Core, `GaussianSum` (the guide's first example, a loop with two invariants) times out (60 s).
It times out also with 300 s, as does `LoopSafe`; for `LoopSafe` Ultimate was still building the proof of
the range check `int32$constraint(i)` after `i := int.add(i, 1)` in the loop, which needs the invariant `i <= n` and the
precondition `n <= 1000`.
The other 7 have no user code in their Core. jverify's emitted Laurel holds only its prelude for `AbsProperty`,
`DataConsistency`, `ObjectRules`, `SimpleNullCheck`, `TypePurity`, `ValidRangesJackson` and
`ValidRangesJacksonFineGrained`, while jverify reports their methods as verified (for example "Verified methods: 5" for
`SimpleNullCheck`). These examples use instance methods; made `static`, `AbsProperty.abs` does appear in the Laurel (and
is then refused by Strata for its constrained return type). So jverify, at this revision, seems to drop instance methods
from the program it sends to Strata and still count them as verified; that is a question for jverify, not measured
further here. Ultimate's SAFE for 5 of them (the other 2 do not read back) therefore says nothing.

### What the Java Core looks like

jverify's Core for `MaxUnsafe` is 165 lines: 8 small datatypes, the range predicates `int8$constraint` … `nat$constraint`
as functions with a body, three heap functions, one procedure per method and one witness procedure per range type:

```
procedure MaxUnsafe?static_max (a : int, b : int, out result : int)
spec {
  requires [requires_0]: int32$constraint(a);
  requires [requires_1]: int32$constraint(b);
  ensures [postcondition_0]: if int.ge(result, a) then int.ge(result, b) else false;
  ensures [postcondition_1]: int32$constraint(result);
  free ensures [postcondition_2]: result == MaxUnsafe?static_max$asFunction(a, b);
  } { ... }
```

No `Any`-style value encoding, no strings, no polymorphism: what Ultimate handles well. Compare `python.md`, where
`x + y` on two Python integers brings strings, lists and datatype axioms.

### The Core syntax gap and `core_named_ops.py`

Strata changed Core's concrete syntax on 3 August 2026 (Strata 4965dccb3, "Core: type-specific named operators"):
integer arithmetic and comparisons went from polymorphic infix operators to type-specific functions.

| Old (jverify's Strata 24b8f04e) | New (Strata f4cb7326, our exporter) |
|---|---|
| `x >= -128 && x <= 127` | `int.ge(x, int.neg(128)) && int.le(x, 127)` |
| `n * (n + 1) /t 2` | `int.safeDivT(int.mul(n, (int.add(n, 1))), 2)` |

`==`, `!=`, `&&`, `||`, `==>`, `!`, `if then else`, maps, labels and `exit` are the same in both. All jverify branches
pin a Strata from April to June (`24b8f04e`, `53a3df53`, `8593f7cf`), so none of them gives current Core.
Strata-Solidity's Strata (`d1fc3a08`, October) already has the new syntax.

`eval/core_named_ops.py` rewrites old Core into new Core for this measurement. It assumes integer operands (jverify has
no floating point and models Java integers as `int`), follows the old grammar's precedences, and leaves anything it does
not recognise alone, so that a wrong guess shows up when Strata type-checks the result: every converted file is
type-checked before it is used. It also quotes a label that is a keyword (`[requires]:` → `[|requires|]:`), which the
old printer writes bare and neither version reads back. It does not handle the other thing the old printer cannot read
back: a constant map, which jverify's Strata prints as a call `const(false)` together with the warning "Unsupported
construct in handleUnaryOps" inside the file. That is why `DataConsistency` and `TypePurity` do not read back.

## Issues on the front ends' side

- **jverify pins an old Strata** (see above). Its Laurel Ion does not read in current Strata ("Missing field
  'staticProcedures'"), nor does its Laurel text (also an old syntax; the printer writes `function f(...): intexternal;`).
- **jverify drops instance methods** from the program it sends to Strata and still reports them verified (above).
- **jverify `--emit-laurel FILE` with a bare file name** fails with a `NullPointerException` (`Files.createDirectories`
  on the missing parent); an absolute path works. `--emit-laurel` writes text Ion, while jverify pipes binary Ion to
  Strata. `--classpath` takes any number of values, so input files must follow a `--`.
- **jverify's old Strata prints Core it cannot read back** for constant maps and keyword labels (above).
- **Strata-Solidity prints a variable named `||`** in `external_calls` (above).
- Strata-Solidity's own results match its golden files exactly.

## Issues on Ultimate's side

- The plugin rejects whole programs for unused prelude declarations (strings, `$MapEntry`): the same finding as for
  Laurel and Python in `python.md`.
- Two internal errors instead of an up-front refusal: alternating quantifiers in a statement, and `$mapConst1` not
  registered as a program function (5 programs each, Solidity).
- The frame quantifier over `Composite` and `Field` is refused (34 Solidity programs).
