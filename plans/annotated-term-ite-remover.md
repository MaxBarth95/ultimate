# Support `:pattern` in NonCoreBooleanSubTermTransformer (IteRemover)

## Context

Three Python programs (`f_test_boolean_logic`, `f_test_control_flow`, `f_test_variable_in_nested_block`) end with
`UnsupportedOperationException: NonCoreBooleanSubTermTransformer does not support AnnotatedTerm`. The strongest
postcondition contains a quantified axiom with a pattern, and `IteRemover` rejects it. Goal: no crash, an equivalent
result, and still an exception for every annotation we do not understand.

## Findings

- **Annotation: `:pattern`.** It is the only annotation in the exports of all evaluated programs of all languages
  (1,853 programs with patterns). `:named` is only put around whole conjuncts when they are asserted in the solver; the
  trace check computes predicates from the transition formulas, not from the named terms. The concrete term at the
  crash has not been printed yet; step 2 does that.
- **Where they come from.** Python graphs have axioms of their own, which `CfgSmtReader` assumes on an extra edge from
  a new entry location. Some checks (`*_terminates_*`) also have patterns in the assumption of the edge.
- **Why only 3 of 802.** All 802 programs have patterns on edges. According to the logs, almost all their
  counterexamples have one step (large blocks); `strongestPostcondition` is then not needed. A crash needs a trace of
  at least 2 steps whose unsat core contains a pattern axiom. About 20 Python iterations have such a length without a
  crash; probably their core has no pattern axiom (to be confirmed).
- **Not specific to Strata.** `Expression2Term` turns Boogie triggers into `:pattern`, so a Boogie program with a
  trigger in an `assume` should crash in the same way.
- **After `IteRemover`:**

| Code | Annotated term |
|---|---|
| `NnfTransformer` (next step in `eliminateLight`) | drops every annotation with a warning in the log, goes on with the subterm |
| `QuantifierPushTermWalker`, `TermContextTransformationEngine` | would throw `unknown term`, but see only NNF output, so no annotation |
| `PrenexNormalForm` | drops annotations without a message; gets predicates, i.e. output of the elimination |
| `Substitution`, free variables, `CommuhashUtils` | handle annotations; the substitution also renames inside patterns |
| `PredicateUnifier.stripAnnotation` | throws for anything but `:quoted`; only for an annotation at the root |

So the crash should not just move. Predicates lose their patterns in the NNF step. That is equivalent (a pattern is
only a hint for instantiation), but the solver then picks its own triggers, which may cost time.

## Change

`trunk/source/Library-SmtLibUtils/src/.../smtlibutils/NonCoreBooleanSubTermTransformer.java`, branch `AnnotatedTerm`
in `convert`:

- **All annotations are `:pattern`** (`SMTLIBConstants.PATTERN`): transform only the subterm and put the **unchanged**
  annotations around the result, with the existing `postConvertAnnotation(old, old.getAnnotations(), newBody)`.
  - Not `super.convert`: it also converts the pattern terms. These need not be Boolean, and taking an ite out of a
    Boolean pattern would give an `or`/`and`, which is not a legal pattern.
  - The pattern stays legal: its terms are unchanged and the quantifier keeps its variables.
- **Any other annotation** (`:named`, `:weight`, ..., also next to a `:pattern`): `UnsupportedOperationException` with
  the class name and the keys. `:named` must not be kept, since the name would then define a different term.
- Update the class comment. `IteRemover` inherits the behaviour; no signature changes.

Not changed: `NnfTransformer` and `PrenexNormalForm`. Within `eliminateLight` only `:pattern` can now reach the NNF
step. Their handling of other annotations affects other callers and goes into the report as an observation.

**Second observation, not part of this fix:** for a Boolean connective, `convert` calls `super.convert(term)` twice,
because a `return` is missing. By reading, the final result is right (the second pass uses the cache), only work is
wasted. I fix it in a commit of its own if you want it.

## Steps

1. Worktree `../ultimate-strata-annotated-term`, branch `strata-annotated-term` from `strata-cfg-reader`. Save this
   plan as `plans/annotated-term-ite-remover.md`. Check for 12 GB of free disk before and after.
2. Reproduce on an unmodified copy of `E/tools/UAutomizer-linux` with one of the three programs, and print the
   annotated term at the throw with temporary logging (not committed).
3. Unit tests: new class `AnnotatedTermTest` next to `UltimateNormalFormTest` in `Library-ModelCheckerUtilsTest`
   (the tests of `Library-SmtLibUtils` live there; it has no test project of its own). Run before and after the fix.
   - `IteRemover`: ite in the body under a pattern; pattern that itself contains an ite; Boolean pattern term; several
     patterns with several terms; nested quantifiers with patterns. Check: no ite left in the body, pattern unchanged,
     result equivalent according to z3.
   - `:named`, `:weight`, and `:pattern` together with `:weight` throw, and the message names the key.
   - `PartialQuantifierElimination.eliminateLight` and `eliminate` on an existential quantifier over a conjunction with
     a pattern axiom and an ite; result equivalent.
   - `PrenexNormalForm` on that output.
4. Apply the fix.
5. Regression programs `QuantifierTriggerInTrace-Safe.bpl` and `-Unsafe.bpl` in
   `trunk/examples/programs/regression/bpl/`: a trigger in an `assume` and a loop, so that traces have several steps.
   Confirm that the safe one crashes without the fix; if not, adapt it until the changed code is reached.
6. Compile `Library-SmtLibUtils` and patch its jar in the copy of the tool (`fast-rebuild.sh`). The frozen tool was
   built from the same code as `strata-cfg-reader` (`VERSIONS.md`), so one jar is enough. Compare the classes in the
   jar with `target/classes`.
7. Commit locally, with the attribution line. No push, no merge.

## Verification

Everything goes to `/home/max/Documents/GIT/ultimate-fork/strata-annotated-term-2026-12` (tool copies, adapted copy of
`runner.py`, logs, `REPORT.md`). `E` is only read; its runner writes next to itself, so the copy gets its own output
paths and reads the programs from `E`.

- **Unit tests:** the new class, plus `UltimateNormalFormTest`, `QuantifierEliminationTest` and `XnfTransformerTest`;
  failures are compared with the unmodified branch.
- **The three programs:** same settings and limits as the evaluation (180 s, 4 GB), and once with `-ea`. Expected: SAFE
  or TIMEOUT, no exception. For a timeout the report says where the time goes and whether the lost patterns
  are the reason. No check that Strata proves may become UNSAFE without an explanation.
- **Sample of 30 programs** with patterns and a verdict: 14 Laurel with traces of several steps (7 SAFE, 7 UNSAFE), 7
  Python, 5 Core, 2 Boole, 2 Solidity. Compare verdict, checks and time with `E/results`. Any difference is run again
  with the unmodified tool.
  - Limit of this sample: before the fix, reaching the changed branch always meant a crash, so these programs did not
    reach it. The sample shows that nothing else changed; the new branch is covered by the unit tests, the Boogie
    programs and the three Python programs.
- **Conditions:** at most 4 runs in parallel, about 30 minutes at most for the sample; on mains power only, and not
  while other runs load the machine. Only processes I started are killed.

## Deviations during the implementation (2026-12-25)

- **`NnfTransformer` had to be changed.** For a negated quantified formula with a pattern it returned `(not (! φ ...))`:
  `convertNot` treated the annotated term as an atom. The annotation then reached the quantifier elimination, which failed
  with `AssertionError: Supported: conjunction and disjunction. Got: not`. `convertNot` now drops the annotation with the
  same warning as `convert` and goes on with the negated subterm.
- **No Boogie programs.** The CFG builder brings formulas into NNF, so Boogie triggers are lost before the trace
  check. The regression programs are `plans/annotated-term/pattern-in-trace-{safe,unsafe}.cfg.json` instead.
- **Tests run with JUnit directly on the jars of the frozen tool.** The Maven build in the worktree took older bundles from
  `~/.m2` for the test project (`SmtSortUtils.STRING_SORT` not found).

## Results (2026-12-25)

- **Unit tests:** `AnnotatedTermTest` 14 of 14 pass; the first 13 were also run without the fix and all failed.
  `UltimateNormalFormTest` and `XnfTransformerTest` pass. `SimplificationTest`: the same two tests
  (`selectOverConstArray01/02`) fail with and without the fix, since cvc5 needs `--arrays-exp`.
  `QuantifierEliminationTest`: under load, 2 of 93 tests ran into their own time limit both with and without the fix;
  run alone, these tests pass with both.
- **Hand-written programs** (`plans/annotated-term`): safe variant ERROR before, SAFE now; unsafe variant UNSAFE before and now.
- **The three Python programs:** ERROR before, TIMEOUT (180 s) now, no exception, also with `-ea`.
  - The time goes into the quantifier elimination of the second counterexample: every simplification of a small atom
    takes 24 s, which is two z3 checks at their 12 s limit.
  - The dropped patterns do not explain this: z3 cannot decide the 12 axioms of these programs within 12 s,
    neither with nor without patterns (the 4 axioms shared by all graphs alone: `sat` at once).
- **Sample of 30 programs** with patterns and a verdict: same verdicts and same results of all checks. None of them reaches
  the changed code (before the fix that was always a crash).

Observations, not changed: `NnfTransformer` (with a warning) and `PrenexNormalForm` (without a message) drop annotations
other than `:pattern`, too. `NonCoreBooleanSubTermTransformer.convert` calls `super.convert` twice for Boolean
connectives because of a missing `return`; by reading, this only costs time.
