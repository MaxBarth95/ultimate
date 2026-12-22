# StrataCoreParser

An Ultimate source plugin (bundle `de.uni_freiburg.informatik.ultimate.source.stratacore`) for Strata Core programs
(`.core.st`). It runs the external exporter strataToBoogie (`trunk/source/StrataToBoogie`), parses the Boogie program
the exporter writes with Ultimate's Boogie parser, and returns it as a Boogie `Unit`. The usual Boogie toolchains,
e.g. `AutomizerBpl.xml`, then apply unchanged. The plan is in `docs/strata-frontend/PLAN.md`.

```
java ... -tc AutomizerBpl.xml -s AutomizerBpl.epf -i file.core.st
```

The settings files are in `trunk/examples/programs/regression/strata`. `AutomizerBpl.epf` stops at the first
violation and reports the other checks as not analyzed. `AutomizerBpl-Strata.epf` is the same with
`Stop after first violation was found = false`: it reports a counterexample for each violated check. Automizer assumes
each check after checking it, so a check that fails only after an earlier violated check holds, where `strata verify`
fails it (`docs/strata-frontend/evaluation.md`, "All violations").

## Preferences

| Label | Default | Meaning |
|---|---|---|
| `Strata to Boogie exporter` | `strataToBoogie` | the exporter; a name without a directory is looked up on the PATH |
| `Keep generated Boogie file` | `false` | write `<input>.bpl` and `<input>.bpl.map.json` next to the input instead of a temporary directory |
| `Cut loops at their invariants` | `false` | verify each loop with a checked invariant as Strata does, from its invariants (`StrataLoopCutter`, `docs/strata-frontend/LOOP-INVARIANTS.md`); a counterexample through a cut is reported as unknown |

## Classes

| Class | Role |
|---|---|
| `StrataCoreSource` | the `ISource`: runs the exporter, maps its diagnostics to results, parses the Boogie file, registers the backtranslator |
| `StrataSourceMap` | reads the source map `<out>.bpl.map.json` (format: README of StrataToBoogie, "Usage") |
| `StrataReachability` | drops the declarations that no procedure with a check reaches, with the axioms that mention nothing reached (`docs/strata-frontend/pruning.md`), so that only what the program reaches is checked for support; then calls the next two |
| `StrataDatatypeQuantifiers` | expands quantifiers over non-recursive datatypes into their constructors, only where no datatype term of a fresh variable is left, so that the result needs no datatype facts (`pruning.md`, part 2) |
| `StrataFunctionInliner` | inlines the functions whose body still has a quantifier over a datatype, so that the checker judges it where it is used (`pruning.md`, part 3) |
| `StrataDatatypeTerms` | evaluates testers, selectors, tags, size facts and equalities of constructor terms in quantifier, function and lambda bodies where that leaves no datatype term of their variables, so that the exporter's guards are no longer needed; finds the datatype terms of bound variables that the checker's witness rule judges, and those of lambda bodies and function values, which get no facts (`docs/strata-frontend/datatype-terms.md`) |
| `StrataSupportChecker` | decides what Ultimate supports (`docs/strata-frontend/PLAN.md`, "Who supports what"): reads the exporter's `{:strata_...}` markers, rejects unsupported constructs with `UnsupportedSyntaxResult` at their Strata location (calls across a scoped axiom, datatype witnesses, `rec` applications, type parameters, `cover`, Strata's own types, operators and literals, quantifiers over function types), drops `rec` definitions and the rank hypotheses of termination lemmas |
| `StrataLambdaEncoder` | function types and lambdas (`docs/strata-frontend/LAMBDAS.md`): `arrow A B` becomes the map type `[A]B`, `$apply(f, a)` the select `f[a]`; applications of lambda terms are beta-reduced, after inlining functions whose signature has a function type; definitions nothing uses are dropped, the others get Strata's trigger `{$lambdaK(k̄)[x]}` |
| `StrataAxiomScope` | Strata's axiom scope (`docs/strata-frontend/AXIOM-SCOPE.md`): a Strata axiom or `distinct` after a procedure or lemma with a body becomes `axiom g ==> F` with a fresh constant `g`, and each later procedure with a body starts with `assume g` (hidden in counterexamples); a call from an earlier procedure to a later body across such an axiom is rejected |
| `StrataLocationRelocator` | gives every Boogie node its Strata location, and every check the message of its Strata obligation |
| `StrataBacktranslator` | translates counterexamples to Strata names |
| `StrataNames` | undoes the exporter's renaming for names that are not in the source map's table |
| `StrataLoopCutter` | optional: cuts loops at their invariants (assert on entry, havoc what the body modifies with an `Overapprox` mark, assume, one iteration, assert, `assume false`) |

## Results

**Locations.** Every node of the Boogie AST gets the Strata range of the `.bpl` line it was parsed from, so results
name Strata lines. A `requires`/`ensures` clause is looked up by its end line, because the Boogie parser starts its
location at the end of the previous symbol.

**Messages.** The exporter writes, for each checked line, what is checked (`check` in the source map). The checks of
assertions, `requires`, `ensures` and loop invariants get it as their message. For example:

| Before | After |
|---|---|
| `assertion with attributes "{ :label "keeps_value" }" can be violated` | `assertion keeps_value can be violated` |
| `procedure postcondition can be violated` | `postcondition next can be violated` |
| `procedure precondition can be violated` (at a call) | `precondition x_pos of Step can be violated` |
| `loop invariant can be violated` | `loop invariant i_le can be violated` |
| `assertion with attributes "{ :label "set_y_calls_Int.SafeDiv_0" }" can be violated` | `check set_y_calls_Int.SafeDiv_0 (precondition of Int.SafeDiv: divisor is not zero) can be violated` |
| `assertion can be violated` (from `decreases`) | `check measure_decrease (the decreases measure of the loop decreases) can be violated` |

Positive results read "... always holds". Only the messages change: the kind of each check (`Spec`) stays, so the
verdicts are the same.

**Counterexamples.** `StrataBacktranslator` is the first translator of the backtranslation chain, i.e. the last one
applied, and maps the Boogie program of the exporter back to Strata:
- identifiers get their Strata names from the source map's table: `t$v2` becomes `t`, `x'` is shown for `x$27`,
  `P$body` becomes `P`, `lemma$L` becomes `L`. The input copy `g$in` of `inout g` is shown as `old(g)`, which is what
  it stands for in Strata; the output `g` is `g`. The measure `$dec1` of a loop at the start of an iteration is shown
  as `decreases`;
- if two variables of a program state get the same Strata name (sibling blocks declaring the same name, or a local
  named like a constant), each is shown as `name@L<line of its declaration>`;
- statements that the exporter generates without a Strata counterpart (`g := g$in`, `$dec1 := m`) are left out. A
  step that calls, returns, or fails is never left out;
- the label attribute of an `assert` is dropped (the message names the obligation).

Statements stay Boogie statements (`g := t + 1;`, `call g := Step(g, i == 0);`), printed with Strata names. A
`var x : int;` without a value appears as `havoc x;`, which gives `x` its arbitrary initial value. If the translation
fails, the counterexample is kept with Boogie names and the error is logged, so that a result is never lost.

Before and after, excerpts of a counterexample for the program of
`trunk/examples/programs/regression/strata/results_inout_trace.core.st` (in a copy without the header comments, so
14 lines higher up):

```
[L12-L21]              g := g$in;
[L14]                  x$v2 := n;
[L15]                  i := 0;
           VAL         [g$in=-3, g=-3, i=0, n=1, x$v2=1]
...
[L16]                  $dec1 := 2 - i;
           VAL         [$dec1=1, g$in=-3, g=-2, i=1, n=1, x$v2=1]
[L16]                  assert $dec1 >= 0;
           VAL         [$dec1=1, g$in=-3, g=-2, i=1, n=1, x$v2=1]
[L17]      CALL        call g := Step(g, i == 0);
           VAL         [c=false, g$in=-2]
[L6-L10]               g := g$in;
[L8-L9]    COND FALSE  !(c)
[L9]                   t$v2 := 2;
[L9]                   g := g + t$v2;
...
[L20]                  assert { :label "keeps_value" } g == g$in + x$v2;
           VAL         [g$in=-3, n=1]
```

```
[L14]                  x := n;
[L15]                  i := 0;
           VAL         [g=-3, i=0, n=1, old(g)=-3, x=1]
...
[L16]                  assert decreases >= 0;
           VAL         [decreases=1, g=-2, i=1, n=1, old(g)=-3, x=1]
[L17]      CALL        call g := Step(g, i == 0);
           VAL         [c=false, old(g)=-2]
[L8-L9]    COND FALSE  !(c)
[L9]                   t := 2;
[L9]                   g := g + t;
...
[L20]                  assert g == old(g) + x;
           VAL         [n=1, old(g)=-3]
```

## Errors

| Situation | Result | Overall verdict |
|---|---|---|
| syntax error (exporter exit 1, kind `syntax`) | `SyntaxErrorResult` at the Strata range | syntax error |
| type error (exit 1, kind `type`) | `TypeErrorResult` at the Strata range | syntax error (test deciders); the CLI prints "no result", as for Boogie type errors |
| construct outside the subset (exit 4) | `UnsupportedSyntaxResult` at the Strata range | unsupported syntax |
| exporter not found, internal error of the exporter (exit 2, 3, or any other), Boogie that Ultimate cannot parse, malformed source map | `ExceptionOrErrorResult` with a `StrataExporterException` | error |
| timeout or cancellation while the exporter runs | `TimeoutResult` | timeout |

`ExceptionOrErrorResult` is what Ultimate's `ResultSummarizer` counts as `ERROR`, what `Ultimate.py` turns into
`ERROR: ExceptionOrErrorResult: ...`, and what the test deciders count as `EXCEPTION_OR_ERROR`, i.e. a failed test.

The exporter's output is read as UTF-8, so non-ASCII text in its messages (`≠`, `ä`) reaches the results unchanged.

## Tests

`trunk/examples/programs/regression/strata/` with `StrataRegressionTestSuite` (UltimateRegressionTest). The verdict is
on the first line of each file. A line `//#Result: text` requires a result whose long description (for a
counterexample: message and trace) contains `text`; a line `//#NotInResult: text` requires that none does. The
`results_*.core.st` files use these to check messages, counterexamples and non-ASCII diagnostics. A first line
`//#Unsupported` expects the plugin to reject the program with an `UnsupportedSyntaxResult` and no other error; the
`unsupported_*.core.st` files test `StrataSupportChecker` this way, with the rejection message in a `//#Result:` line.
