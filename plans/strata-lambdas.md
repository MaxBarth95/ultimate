# Step 15: function-typed values and lambdas in Ultimate (Strata frontend)

## Context

`docs/strata-frontend/census.md` (step 14) puts lambdas and function-typed values first among the features the
plugin still rejects. Since step 13 the exporter writes them faithfully:
- `arrow A B` is a marked type;
- each lambda is lifted to `$lambdaK(captures)` with a defining axiom over `$apply`;
- applications use `$apply`.

Only `StrataSupportChecker` rejects them. By the design rule in `PLAN.md` ("Who supports what"), support is added
in the plugin alone.

**Not overfitted.** The design follows Strata's *definition* of function types, not the corpus:
- the Lambda dialect: abstraction, application, equality, quantifiers, and `arrow` allowed in every type position;
- `Strata/Transform/LambdaLift.lean`;
- `Strata/Languages/Core/SMTEncoder.lean`.

Tests come from a feature matrix over that definition. The corpus is used only to measure.

## Step 0: branch

`git switch -c strata-lambdas` from `strata-frontend` (`ea42c8c418`), in this worktree. Then save this plan as
`plans/strata-lambdas.md` (memory rule), and add "Step 15" to `docs/strata-frontend/PLAN.md`.

## Step 1: write the design document first, `docs/strata-frontend/LAMBDAS.md`

Commit it before the code; after the measurements it gets a results section. Contents:

1. **Strata's meaning of function types.**
   - Function values are total and extensional: `A -> B` is the SMT sort `(Array A B)`, so equality is
     extensional.
   - Lambda lifting gives each abstraction a first-order symbol and a defining axiom with the trigger
     `$lam(k̄)[x]`.
   - An operator used as a value is eta-expanded.
   - A satisfiable query that quantifies over a function type is reported as `unknown` (`markSpuriousModels`).
   - Strata's SMT encoding refuses some higher-order types (an array indexed by an array, because cvc5 rejects it),
     or applies such values as opaque uninterpreted functions.
2. **The exchange.** What the exporter writes (`arrow`, `$apply`, `$lambdaK`, `{:strata_lambda_def}`), with an
   example.
3. **How Ultimate handles such a program.** The plugin pipeline (checker, then encoder, then relocation), then
   BoogiePreprocessor (function inlining), then Boogie2SMT (`[A]B` becomes an SMT array, axioms are asserted into
   every solver, triggers become `:pattern`), then trace checks and interpolation. A worked example from `.core.st`
   to the SMT query.
4. **Expressiveness against Strata.** A table, one row per construct:
   - closed and capturing lambdas, nested and curried lambdas, lambdas under quantifiers;
   - function-typed parameters, locals, constants, globals, results and `inout`;
   - function-typed datatype fields, maps of functions and functions of maps;
   - higher-order arguments;
   - equality of functions, `havoc`, `old`;
   - operators as values, partial application;
   - quantifiers over function types;
   - polymorphic function types;
   - lambdas inside `rec` functions.

   Each row says whether Strata verifies it, whether Ultimate does, and why. Expected answer:
   - **equal** for everything except quantifiers over function types (rejected, see §5) and polymorphism (a
     separate feature, still rejected);
   - **stronger** for higher-order types. Strata refuses arrays indexed by arrays for cvc5's sake; Ultimate's
     solvers (SMTInterpol, z3) accept them, so Ultimate keeps the full extensional meaning there. This must be
     confirmed by a test.
5. **Soundness, per verdict.**
   - **SAFE.** The encoding is Strata's own. Every model of the Strata program extends to a model of the Boogie
     program, by interpreting `$lambdaK(k̄)` as the function the lambda denotes. An `unsat` from the solver
     therefore holds. The rewrites keep this:
     - beta-reduction is an instance of a defining axiom;
     - dropping the definition of a symbol that nothing else uses is a conservative extension;
     - a trigger restricts only instantiation, never meaning.
   - **UNSAFE.** Ultimate reports a counterexample only for a trace whose query is `sat` together with every axiom.
     - **SMTInterpol** (default settings) answers `sat` only when it is complete for the "almost uninterpreted"
       fragment (`QuantifierTheory.checkCompleteness`). Otherwise it answers unknown, and Ultimate reports unknown.
     - **z3** (FPandBP) answers `sat` only with a model that satisfies the axioms.
     - **Spurious models.** A model may contain only some of the functions. A quantifier over a function type can
       then hold in the model and fail over all functions, so the plugin rejects it, as Strata marks it.
       - The defining axioms are exempt: they quantify over captured values, but each is a definition, so a model
         extends to all functions. Their bodies are still checked.
       - This argument is written out and marked "argued, not proved", as in `LIMITATIONS.md` §1.3.
   - **Remaining semantic gaps.** None for `arrow`. Both sides are extensional, unlike Strata's `Map` without
     `--use-array-theory`, a known difference that predates this step.
6. **Completeness and performance.** These are honest limits, not soundness issues.
   - A program that keeps a defining axiom whose body uses arithmetic gets no counterexample under the default
     settings: SMTInterpol says unknown.
   - Beta-reduction removes the axiom wherever the function position is a lambda term. That is the reason for it,
     on general grounds, not because of the corpus.
   - Where the value flows through a variable, the axiom stays.
     - SAFE remains possible: the trigger matches modulo `g = $lambdaK(y)`.
     - UNSAFE needs z3.
   - On your suggestion of quantifier elimination: Ultimate's `PartialQuantifierElimination` cannot remove these
     axioms. They are universal definitions over uninterpreted symbols, not projections, and Ultimate never applies
     PQE to axioms. Beta-reduction is the substitution step it would perform. PQE stays an option for the case
     where a variable holds the lambda, if the measurements call for it.
7. **What is rejected, and why.** Open questions, among them accepting quantifiers over function types while
   turning UNSAFE into unknown, as Strata does. That would need result post-processing in Ultimate.

## Step 2: implementation (plugin only, general)

**`StrataSupportChecker.java`** (`trunk/source/StrataCoreParser/src/.../stratacore/`)
- In `checkOpaque`, remove the rejections of `{:strata_lambda}`, `{:strata_apply}` and `type arrow`. In `theory()`,
  remove the `arrow` case.
- New rule `checkFunctionTypeQuantifiers`.
  - It rejects a quantifier whose bound variable's type contains `arrow`: directly, under a type constructor or map,
    or through the fields of a datatype, read from its constructor signatures.
  - It looks everywhere: procedures, contracts, axioms, function bodies, and the bodies of definitions.
  - The bound variables of the `{:strata_lambda_def}` axioms are exempt.
- Polymorphism stays rejected by `checkPolymorphism`. `isOpaque` keeps skipping the generic `$apply<a,b>` and
  `arrow $a0 $a1`, which the encoder removes.

**New `StrataLambdaEncoder.java`**
- Called from `StrataCoreSource.java:~257` on `checked.unit()`, before relocation.
- If there is no `{:strata_type "arrow"}`, it returns the same unit. Programs accepted in step 14 are then
  provably unaffected.

It works in this order:
1. **Parse each definition.** `{:strata_lambda_def}`: `forall k̄, x :: $apply($lambdaK(k̄), x) == e`. Any other
   form throws `StrataExporterException` (exporter/plugin contract; memory: always throw).
2. **Types.** `arrow A B` becomes `[A]B`, recursively, in every type position: variables, parameters, results,
   constants, quantifier parameters, function signatures, constructor and selector signatures.
3. **Applications.** `$apply(f, a)` becomes `f[a]`.
4. **Beta-reduction, to a bounded fixpoint.**
   - `$lambdaK(t̄)[a]` becomes `e[k̄ := t̄, x := a]`. The substitution avoids capture by renaming inner bound
     variables, and gives copied nodes the location of the application.
   - Beforehand, inline every application of a function with a body when an argument contains a lambda term. This
     does exactly what Ultimate's `FunctionInliner` would do later, only earlier, so that the head becomes visible.
   - When the bound is reached, the axioms handle the rest, which is still faithful.
5. **Drop unused definitions.** Drop every `$lambdaK` declaration and definition that nothing kept refers to, up to
   a fixpoint. Drop the declarations of `arrow` and `$apply`.
6. **Remaining definitions.** They become `forall k̄, x :: {$lambdaK(k̄)[x]} $lambdaK(k̄)[x] == e`.

Notes:
- Build AST nodes as `BoogiePLParser` does, before type checking, and check that on the first test.
- Copy annotations with `ModelUtils.copyAnnotations` wherever statements are rebuilt, as `dropRankHypotheses`
  does.
- `StrataBacktranslator` and `StrataNames`: check one counterexample with a function-typed variable and fix only
  what breaks.

## Step 3: tests from a feature matrix, not from the corpus

One regression file per row of the `LAMBDAS.md` §4 table, in `trunk/examples/programs/regression/strata/`. Each
gets a SAFE twin and an UNSAFE twin where that makes sense, the `strata verify` verdict recorded in the file, and
`//#Result:` lines on the Strata check. The rows to cover:
- capture of parameters, locals and bound variables;
- curried and nested lambdas;
- a lambda under `forall`/`exists`;
- a lambda in a contract, an invariant and an axiom;
- function-typed `inout`/`out` parameters, and `old`;
- `havoc`, used as an unknown function;
- extensional equality, and inequality;
- a function-typed datatype field;
- a map of functions;
- a function taking a function (array indexed by array);
- partial application and an operator as a value;
- a lambda reached only through a variable, where the axiom stays. Run it under both settings, and record that the
  default settings give unknown for its UNSAFE twin.
- `//#Unsupported` files for a quantifier over a function type: directly, inside a map, and through a datatype
  field.
- `unsupported_lambda.core.st` becomes a supported test.

The exporter's golden tests are unchanged: 71 of 71.

## Verification

1. `mvn -o -q compile` for `StrataCoreParser`. Then a full build with `makeFresh.sh -o linux -p Automizer`, with
   the product jars compared against the target jars. Follow the ultimate-build-test skill.
2. `StrataRegressionTestSuite` under both settings, with the bundled z3 4.15.4 first on `PATH`. Every test passes.
3. **Corpus, as measurement only:**
   - `eval/plugin_census.py` gives the new accepted count and the remaining rejection table.
   - A new `eval/lambda_eval.py`, modelled on `rec_ground.py`, runs Automizer and `strata verify` on every newly
     accepted program and tabulates agreement, unknowns and timeouts. **Required: no opposite verdicts.**
   - `eval/run.sh` and `analyze.py` on the full set: the step-14 verdicts of programs without `arrow` are unchanged.
4. Fill in `LAMBDAS.md` with the results.
5. Update the other docs:
   - `PLAN.md` step 15;
   - `census.md` "Step 15";
   - `LIMITATIONS.md`: §1.3 for the new argued rule, §3.1, §4, §6, and §7 item 1;
   - `EXCHANGE.md` §3.4;
   - the plugin README.
6. Commit "Strata frontend step 15: function-typed values and lambdas in the plugin" (the design doc commit comes
   first). Push only on your word, after verification passes.

## Critical files

- `trunk/source/StrataCoreParser/src/de/uni_freiburg/informatik/ultimate/source/stratacore/StrataSupportChecker.java`
- `.../stratacore/StrataLambdaEncoder.java` (new)
- `.../stratacore/StrataCoreSource.java` (call site, around line 257)
- `docs/strata-frontend/LAMBDAS.md` (new), plus `PLAN.md`, `census.md`, `LIMITATIONS.md`, `EXCHANGE.md`
- `trunk/examples/programs/regression/strata/lambda_*.core.st`
- `docs/strata-frontend/eval/lambda_eval.py` (new)

## Outcome (2026-12-20)

- Implemented as planned. Measured: Strata's quantified lambda definitions make z3 run every satisfiable query to
  its 12 s timeout, so programs whose lambdas stay in state time out (LAMBDAS.md §6). Decision (user): keep Strata's
  definitions, no extra solver option, and ask again at the end about ground instances (LAMBDAS.md §7 item 1).
- Probes that only time out stay in `docs/strata-frontend/lambda-probes/`; the regression files cover the
  constructs that finish.
- Full-set rerun not done: programs without a function type are unchanged by construction, and the census shows
  that none of them changed (LAMBDAS.md §8.2).
- Ground instances, examined afterwards (2026-12-20): the injective capture fact first proposed is unsound, the
  sound choice fact proves nothing, and the injective fact is sound only under strong conditions. Decision (user):
  only correct the docs (LAMBDAS.md §7 item 1).
