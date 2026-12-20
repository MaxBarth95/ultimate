# How a Strata Core program reaches Ultimate Automizer

This document explains, step by step, what happens between a `.core.st` file and an Automizer verdict. It covers the
exchange protocol between the two tools (command line, files, exit codes, diagnostics, source map), the three Boogie
dialects involved, the translation of each construct, and how results come back in Strata terms.

**Revisions:**
- branch `strata-frontend` at `979b266cb2`;
- Strata `f4cb73261`, Strata-DDM `65a27693`, Lean `v4.35.0`.

**Examples:** every example below was produced by running the tools. The inputs and outputs are in
`exchange-example/` next to this file.

## 1. Overview

```
 file.core.st
     │
     ▼
 Ultimate: StrataCoreParser (ISource for *.core.st)
     │   1. starts the external process
     │        strataToBoogie <abs path>/file.core.st <tmp>/out.bpl
     │
     │      ┌────────────── strataToBoogie (Lean, uses Strata as a library) ──────────────┐
     │      │ parse (Strata-DDM) → type check → Strata passes → export                   │
     │      │ writes: out.bpl, out.bpl.map.json                                          │
     │      │ stdout: one JSON diagnostic per line   exit code: 0 / 1 / 2 / 3 / 4        │
     │      └────────────────────────────────────────────────────────────────────────────┘
     │
     │   2. exit code ≠ 0 → results at the Strata range, empty program
     │   3. exit code = 0 → reads the source map, parses out.bpl with Ultimate's Boogie parser
     │   4. relocates every AST node to its Strata range, rewrites Check messages
     │   5. registers StrataBacktranslator, deletes the temporary directory
     ▼
 Boogie Unit ──► Boogie preprocessor ──► IcfgBuilder ──► TraceAbstraction (unchanged)
     │
     ▼
 results: Strata lines, Strata obligation names, counterexamples with Strata variable names
```

The exchange is **one-way and file-based**. Ultimate sends nothing to the exporter but the two paths. The exporter
sends back:
- a Boogie program;
- a JSON source map;
- a list of JSON diagnostics;
- an exit code.

There is no protocol version: the plugin and the exporter come from the same branch and are meant to be built
together.

**Why this split** (a decision recorded in `docs/strata-frontend/PLAN.md`):
- **The exporter:** only Lean code can reuse Strata's own parser, type checker, passes and evaluator. Strata's
  meaning is therefore decided by Strata's code, not by a re-implementation.
- **The plugin:** only Java code can attach results to Ultimate's AST and translate counterexamples.
- **The format between them** is the one Ultimate already reads: Boogie.

## 2. The three dialects

The exchange touches three languages that look alike but differ in meaning. The exporter writes a fourth,
deliberately small one: the subset of Ultimate's Boogie whose meaning in Ultimate is known to be right.

### 2.1 Strata Core

Strata Core is the input. In its text form:
- **Header:** a program starts with `program Core;`.
- **Operators are named functions:** `int.add(x, 1)`, `int.le(i, n)`, `bv8.sMod(b, c)`, `List..isCons(l)`. Only
  `==`, `!=`, `!`, `&&`, `||`, `==>`, `<==>` and `if-then-else` have their own syntax.
- **No global variables:** state is passed through `inout` parameters, and `old g` (without parentheses) is the
  entry value of an `inout` parameter.
- **Labels:** contract clauses, asserts, invariants, axioms and lemmas carry labels: `requires [n_pos]: …`. Strata
  names unlabelled ones itself, e.g. `Main_ensures_1`.
- **Two kinds of body:** structured (`if`, `while`, labelled blocks with `exit L`) or `cfg` (blocks with `goto`,
  `branch … goto … else goto …`, `return`).
- **Declarations:**
  - `const` optionally has a value;
  - `axiom` and `distinct` apply only to what follows them;
  - `lemma` is proved and never assumed;
  - `cover` asks for reachability;
  - `opaque` hides a procedure's body from callers.
- **Types:**
  - `int`, `bool`, `real`, `bv W8` (written `bv8` in operator names), `Map K V`, strings, sequences, sets, regex;
  - abstract types, synonyms, datatypes (also mutual and parametric);
  - polymorphic functions and procedures.
- **Functions:** with or without a body, with `requires`, `rec` (recursive, with `decreases`, termination checked
  by Strata), lambdas.
- **Meaning:** Strata defines an execution semantics and checks it modularly. `strata verify` replaces each call by
  the callee's contract and cuts each loop at its invariants, and it answers pass, fail or unknown per obligation.

### 2.2 Standard Boogie

Standard Boogie, as in the Boogie verifier, is the language Strata Core most resembles. The intended meanings differ
in several places:
- **Globals:** Boogie has global variables with `modifies`, and `old(e)` for any expression over globals.
- **Contracts:** `free requires` is assumed in the body only; callers neither check nor assume it.
- **Calls and loops** are verified modularly, as in Strata.
- **Axioms** are global.
- **After `assert e`,** `e` is assumed.
- **Labels:** `break L` leaves the labelled loop or `if`, and labels are unique per body.
- **Builtins:** `{:bvbuiltin "bvadd"}` maps a function to an SMT operator, and `where` clauses constrain
  `havoc`.
- **Types:** polymorphism (`<T>`), parameterised types and (in newer versions) datatypes exist.

### 2.3 Ultimate's Boogie

Ultimate has its own grammar and its own meaning for Boogie, and the differences matter here. Each item was checked
in the study, by reading the code or running a probe; `probe-rerun.md` lists the probes.

| Topic | Ultimate's Boogie |
|---|---|
| Calls | **Enter the callee's body.** Only bodyless callees are replaced by their contract |
| Loops | **Iterated, not cut.** An invariant is checked at every visit of the loop head, then assumed |
| Entry points | Library mode: **every procedure with a body is an entry**, with its `requires` assumed |
| `free requires` | Never checked; it blocks the caller's path at the callee's entry, so callers effectively assume it after the call |
| `old` | Only for globals; `old(x)` of a parameter is `x`. In entry procedures, `old(g)` is not tied to the entry value: an open bug |
| `break L` | **Ignores the label** and leaves the innermost loop. `goto` works |
| Labels | Duplicates are not rejected, and control flow mixes |
| Functions with a body | **Expanded at every use**, which overflows the stack for a recursive one. With `{:inline false}` they become a quantified axiom |
| Builtins | `{:builtin "f"}` with `{:indices …}` works. **`{:bvbuiltin}` is ignored**, so the function stays uninterpreted. `{:const_array}` makes constant maps |
| Extract | `b[hi:lo]` with literal bounds, `hi` exclusive; `++` is concatenation |
| `where` | Parsed, **ignored** by `havoc` |
| Polymorphism | Any type parameter **throws** (`Unsupported type $_1`) |
| Datatypes, lambdas, `let`, `div`/`mod` keywords, coercions | **No syntax** |
| Attributes | Allowed on `assert`, `assume`, `call`, labels and declarations. **Not on `requires`, `ensures`, `invariant`** |
| Local variables | Only at the start of a body, declared once per body |
| `/` and `%` on `int` | SMT `div` and `mod`, Euclidean; they match Strata's `int.div` and `int.mod`, also for negative operands and zero |
| Maps | SMT arrays, **extensional** |

### 2.4 The dialect the exporter writes

From these differences follow the rules for what the exporter emits. It uses:
- **declarations:** `type T;` without parameters, `const` without `unique`, `function` with or without a body
  (never recursive), and `axiom`;
- **procedures** with in-parameters and `returns`, `requires`, `ensures`, `free requires`, `free ensures`. There
  is **never a `modifies` clause, and there are never global variables**;
- **statements:** locals declared at the top of the body, assignment, `havoc`, `assume`, `assert` with
  `{:label "…"}`, `call`, `if`, `while` with `invariant`, `goto`, labels, `return`;
- **builtins and literals:** functions with `{:builtin}`, `{:indices}` or `{:const_array}`; `NbvW` literals, `++`
  and `b[hi:lo]`.

It never uses:
- `break`, `where`, `{:bvbuiltin}`, `old`, `unique` or `implementation`;
- a recursive function body.

Since step 11 it writes type parameters where Strata has them (`type T a;`, `function f<a>(x: a): a`,
`procedure P<a>(x: a)`, `(forall<a> x: a :: e)`), and the plugin rejects them.

**Markers (since step 10).** The exporter writes everything Strata supports (`PLAN.md`, "Who supports what"). What
Boogie has no syntax for, or what has another meaning in Boogie, is written as Boogie that Ultimate's parser reads,
with a `{:strata_...}` attribute that says what it stands for. The plugin's `StrataSupportChecker` reads these
markers and decides what Ultimate can verify.

| Marker | On | Meaning |
|---|---|---|
| `{:strata_axiom}`, `{:strata_distinct}` | `axiom` | A Strata axiom, or one pair of a `distinct`. As in Strata, it applies only to the procedures and lemmas declared after it; the declarations are in Strata's order |
| `{:strata_rec}`, `{:strata_rec "unverified"}` | `function` | A `rec` function, without a Boogie body. `unverified`: Strata checks no termination for it |
| `{:strata_rec_def "f"}` | `axiom` | The definition of the `rec` function `f`: `(forall x :: f(x) == body)`, with the body as Strata's passes leave it |
| `{:strata_rec_value}` | `axiom` | The value of a ground application, `f(5) == 120`, computed by Strata's evaluator. A true fact |
| `{:strata_rec_no_value "why"}` | `axiom` | A ground application whose value the evaluator did not compute, and why: `f(5) == f(5)` says nothing |
| `{:strata_datatype}` | `type` | A Strata datatype |
| `{:strata_constructor}`, `{:strata_tester}`, `{:strata_selector}` | `const`, `function` | Its constructors, testers and selectors |
| `{:strata_rank}` | `function` | `D$size`, which stands for Strata's `adtRank` |
| `{:strata_generated}` | `procedure` | A lemma that Strata generates (termination, well-formedness) |
| `{:strata_block}` | `procedure` | A top-level block command (`$block1`); a procedure like any other |
| `{:strata_type "n"}` | `type` | A type of Strata's own that Boogie lacks (`string`, `regex`, `Sequence a`, `Set a`, ...), uninterpreted (step 12) |
| `{:strata_op "n"}` | `function` | An operator of Strata's factory that Boogie lacks, uninterpreted, with the factory's signature: `$strata$Str$2ELength` for `Str.Length` (step 12) |
| `{:strata_string "carrier", e1, ...}` | `const` | A string literal, with its carrier and its elements exactly: `{:strata_string "smt", 97, 98}` for `"ab"` (step 12) |
| `{:strata_literal "text"}` | `const` | Any other literal without Boogie syntax, with Strata's text for it (step 12) |
| `{:strata_lambda}` | `function` | A lambda, lifted (step 13): `$lambdaK` of the bound and program variables the lambda reads, of the marked type `arrow T R` |
| `{:strata_lambda_def "$lambdaK"}` | `axiom` | Its definition: `(forall ..., $x: T :: $apply($lambdaK(...), $x) == (body))` |
| `{:strata_apply}` | `function` | `$apply<a, b>(f: arrow a b, x: a): b`, the application of a function-typed value (step 13) |
| `{:strata_cover "l", b}` | `assume true` | Strata's `cover [l]: b`, which asks whether some execution reaches it with `b` true. As an `assume true` it changes nothing |
| `{:strata_termination}` | `procedure` | A termination lemma; its hypotheses are Strata's rank axioms |

The source map's `value` field (§3.3) belongs to the same vocabulary.

**Every statement and every contract clause is on its own line.** That makes the `.bpl` line the key of the
source map.

## 3. The protocol

### 3.1 Starting the exporter

`StrataCoreSource.parseFile` (Java):

1. **Find the exporter:** the preference *Strata to Boogie exporter* (default `strataToBoogie`). A name without a
   directory is looked up on the `PATH`. If it isn't found, the result is an `ExceptionOrErrorResult` that says how
   to install it.
2. **Choose the output directory:** a fresh temporary directory `ultimate-strata-…`, with the output file
   `out.bpl`. If the preference *Keep generated Boogie file* is set, the output goes next to the input as
   `file.core.st.bpl`.
3. **Run the exporter:** the command is `<exporter> <absolute input path> <output .bpl path>`, started through
   Ultimate's `MonitoredProcess` with the output directory as working directory.
   - **Timeout:** the toolchain's timeout applies. On timeout or cancellation the process is killed after a 200 ms
     grace period, and the result is a `TimeoutResult`.
   - **Output streams:** stdout and stderr are read concurrently, so neither pipe can fill up and block the
     exporter. Both are decoded as UTF-8.
4. **Clean up:** the temporary directory is deleted when the plugin is done, except when Ultimate's Boogie parser
   rejects the output. That is an exporter bug, and the file is kept for inspection.

### 3.2 What the exporter returns

**Exit codes:**

| Exit code | Meaning | Files written | What the plugin reports |
|---|---|---|---|
| 0 | success | `out.bpl`, `out.bpl.map.json` | (continues with §3.4) |
| 1 | syntax or type error | none | `SyntaxErrorResult` or `TypeErrorResult` at the Strata range |
| 2 | wrong command line | none | `ExceptionOrErrorResult` |
| 3 | internal error | none | `ExceptionOrErrorResult` |
| 4 | construct outside the supported subset. By the design rule in `PLAN.md`, "Who supports what", this is to be only a construct Strata cannot verify either; steps 10 to 14 move the other rejections into the plugin | none | `UnsupportedSyntaxResult` at the Strata range |

**Diagnostics** go to stdout, one JSON object per line:

```json
{"kind":"type","message":"Procedure 'P': Impossible to unify (arrow int bool) with (arrow bool _).\nFirst mismatch: int with bool.","range":{"endColumn":45,"endLine":2,"startColumn":17,"startLine":2},"severity":"error"}
{"kind":"unsupported","message":"unsupported: `cover`","range":{"endColumn":33,"endLine":2,"startColumn":17,"startLine":2},"severity":"error"}
```

- `kind` is `syntax`, `type`, `unsupported` or `internal`.
- `range` uses 1-based lines and columns, with `endColumn` exclusive. It is left out when unknown, and the result
  is then placed on the whole file.
- The two lines above are the exporter's real output for `assert [a]: int.lt(1, true)` and for `cover [c]: true`.

**stderr** is not structured. It is only appended to the message of an `ExceptionOrErrorResult`.

### 3.3 The source map

`out.bpl.map.json` has three sections. These excerpts come from the example in §5.

**`lines`:** for each line of the `.bpl`, a 1-based number written as a string, the Strata range it comes from.
Optional fields:
- `label`: the Strata label;
- `check`: what is checked on this line, as a noun phrase for messages;
- `generated`: the line's statement has no Strata counterpart;
- `value` (since step 10): the formula on this line is one that Strata uses as a value or condition, which later
  claims can depend on either way, although Boogie states it as an `assume` or `assert`: the conditions of a `cfg`
  branch and the decrease of a loop measure.

```json
"14": {"check":"precondition n_pos of Main","label":"n_pos","startLine":16,"startColumn":8,"endLine":16,"endColumn":39},
"18": {"generated":"inoutEntry","startLine":15,"startColumn":1,"endLine":30,"endColumn":3},
"23": {"generated":"measure","startLine":21,"startColumn":17,"endLine":21,"endColumn":30},
"24": {"check":"check measure_lb (the decreases measure of the loop is not negative)","label":"measure_lb", …},
"34": {"check":"assertion g_grew","label":"g_grew","startLine":29,"startColumn":3,"endLine":29,"endColumn":49}
```

A free clause has a `label` but no `check`, since nothing checks it.

**`procedures`:** each Boogie procedure, the Strata procedure or lemma it comes from, and the Strata name of each
of its variables.
- Procedure `kind`: `procedure`, `opaqueBody` (for `P$body`) or `lemma` (for `lemma$L`).
- Variable `kind`: `in`, `out`, `inout`, `inoutEntry`, `local` or `measure`.

```json
"Main": {"kind":"procedure","line":15,"name":"Main","variables":{
  "g":    {"kind":"inout","line":15,"name":"g"},
  "g$in": {"kind":"inoutEntry","line":15,"name":"g"},
  "i":    {"kind":"local","line":18,"name":"i"},
  "$dec1":{"kind":"measure","line":21,"name":"decreases"}, …}}
```

**`globals`:** Strata names of constants and functions. `kind` is `constant`, `function`, `constructor`, `tester`
or `selector`.

```json
{"limit": {"kind":"constant","line":3,"name":"limit"}}
```

### 3.4 What the plugin does with a successful export

1. **Read the source map** (`StrataSourceMap.read`). If it is malformed, the result is an `ExceptionOrErrorResult`.
2. **Parse `out.bpl`** with Ultimate's own Boogie `Lexer` and `Parser`. The result is a Boogie `Unit`, the same
   object a `.bpl` input would give.
3. **Check support** (`StrataSupportChecker`, since step 10). It reads the markers (§2.4) and rejects what Ultimate
   does not support, each as an `UnsupportedSyntaxResult` at its Strata location:
   - a Strata axiom or `distinct` after the first procedure or lemma;
   - `rec` functions marked unverified, without parameters or without a definition;
   - applications of `rec` functions to arguments that are not ground, and ground applications without a value;
   - datatype quantifiers that need a witness (`LIMITATIONS.md` §4.4);
   - since step 11: type parameters (of types, datatypes, functions, procedures, lemmas and quantifiers) and `cover`;
   - since step 12: Strata's own types, operators and literals (`strata_type`, `strata_op`, `strata_string`,
     `strata_literal`), each at the Strata range of its first use;
   - in step 13 also lambdas, function-typed values and their applications. Since step 15 it accepts them and
     rejects instead each quantifier over a type that contains a function type (`LAMBDAS.md` §5.3). The
     declarations of a heap program that Strata's heap elaboration generates have no Strata range; their
     rejections are at line 1.
   It also drops the `rec` definitions, which z3 cannot use, and the rank hypotheses of termination lemmas.
   Then `StrataLambdaEncoder` (step 15) turns `arrow A B` into `[A]B` and `$apply(f, a)` into `f[a]`, beta-reduces
   applications of lambda terms, drops unused lambdas, and gives the remaining definitions Strata's trigger
   (`LAMBDAS.md` §3.1). A program without `arrow` passes unchanged.
4. **Relocate** (`StrataLocationRelocator.relocate`). It walks the whole AST and does three things:
   - **Locations:** it replaces each node's location by the Strata range of its `.bpl` line. Nodes without a
     location inherit their parent's.
   - **Contract clauses:** the parser starts the location of a `requires`, `ensures` or `modifies` clause at its
     optional `free` keyword. Without that keyword, the start is the end of the previous symbol, i.e. the previous
     line. Such a clause is therefore looked up by its **end** line, which is why every clause is on its own line.
   - **Check messages:** it gives each `assert`, `requires`, `ensures` and loop invariant that has a `check` entry
     new messages built from it. The kind of each check (`Spec`) is unchanged, so verdicts can't change; only the
     wording does.
   - **Generated statements:** it collects the statements on lines marked `generated`, for the backtranslator.
5. **Store the tables:** the identifier tables (`procedures`, `globals`) are stored for the backtranslator.
6. **Hand over:** the `Unit` goes to the rest of the toolchain, and `StrataBacktranslator` is registered as the
   first translator of the backtranslation chain.

From here on, the toolchain does not know the program came from Strata.

## 4. Inside the exporter

`trunk/source/StrataToBoogie/StrataToBoogie/Driver.lean`, function `run`, about 2,150 lines of Lean in total.

| Stage | Strata API | Failure → exit code |
|---|---|---|
| Parse with the Core dialect | `StrataDDM.Elab.elabProgram`, then `Core.getProgram` | `syntax` → 1 |
| Type check | `Core.typeCheck Core.VerifyOptions.quiet` | `type` → 1. A heap-API program (recognised with `Core.Heap.Hosting.withHostedHint`) is read again as `strata verify --heap-api on` reads it, `Core.getProgram (heapApi := true)` and `Core.typeCheck` with `heapApi`: Strata elaborates the heap to ordinary Core (step 13). Its errors → 1; a `spec separation(h)` contract (`Core.separationSpecProc?`), which `strata verify` refuses too → 4 |
| Reject polymorphic procedures and lemmas | (exporter) | 4 |
| Turn `cfg` loop invariants into asserts; drop those of unreachable blocks | (exporter, as Strata's `cfgLoopElim` does) | non-expression invariant on a reachable block → 1 |
| Strata's passes, in the order `strata verify` runs them | `Core.runTransforms` with `eraseAscriptionsPipelinePhase`, `termCheckPipelinePhase`, `precondElimPipelinePhase .lemmas`, then `monomorphizeFunctionsPipelinePhase` | 1 or 4 |
| Prepare `rec` functions | rank functions `D..adtRank`; preconditions; evaluator from `Core.Program.run (inlineBodiedFunctions …)` | — |
| Export | `exportProgram` in `Export.lean` | `unsupported` → 4, `internal` → 3 |
| Write | `out.bpl`, `out.bpl.map.json` | — |

**What the passes leave for the export:**
- `precondElim` turns every precondition of a partial operator (`int.safeDiv`, `bv8.safeAdd`, a selector such
  as `List..head`) and every function `requires` into an `assert` before the statement, guarded when it sits under
  `&&`, `||`, `==>` or `if`. It also adds well-formedness lemmas for function bodies and axioms.
- `termCheck` adds termination lemmas for `rec` functions.
- `monomorphizeFunctions` copies polymorphic functions per type use.

The exporter then only translates; it never re-implements one of these checks. Calls and loops survive the passes
unchanged, which is what execution semantics needs.

`STRATA_TO_BOOGIE_DUMP=<file>` writes the program as the passes leave it, for debugging.

## 5. A worked example

`exchange-example/Example.core.st`, with Strata line numbers:

```
 1  program Core;
 2
 3  const limit : int := 3;
 4
 5  procedure Inc(inout g : int, d : int)
 6  spec {
 7    free requires [d_nonneg]: int.ge(d, 0);
 8    requires [d_small]: int.le(d, limit);
 9    ensures [grows]: int.ge(g, old g);
10  }
11  {
12    g := int.add(g, d);
13  };
14
15  procedure Main(inout g : int, n : int)
16  spec { requires [n_pos]: int.gt(n, 0); }
17  {
18    var i : int := 0;
19    outer: {
20      while (int.lt(i, n))
21        decreases int.sub(n, i)
22        invariant [i_le]: int.le(i, n)
23      {
24        if (int.gt(i, 5)) { exit outer; }
25        call Inc(inout g, 1);
26        i := int.add(i, 1);
27      }
28    }
29    assert [g_grew]: int.ge(g, int.add(old g, 1));
30  };
```

`strataToBoogie Example.core.st Example.bpl` exits with 0 and writes this file. The arrows show the Strata line
each line maps to:

```
 1  const limit: int;                                   ← 3
 2  axiom limit == 3;                                   ← 3
 3
 4  procedure Inc(g$in: int, d: int) returns (g: int)   ← 5-13
 5    free requires d >= 0;                             ← 7   label d_nonneg, no check
 6    requires d <= limit;                              ← 8   check "precondition d_small of Inc"
 7    ensures g >= g$in;                                ← 9   check "postcondition grows"
 8  {
 9    g := g$in;                                        ← 5-13 generated: inoutEntry
10    g := g + d;                                       ← 12
11  }
12
13  procedure Main(g$in: int, n: int) returns (g: int)  ← 15-30
14    requires n > 0;                                   ← 16  check "precondition n_pos of Main"
15  {
16    var i: int;                                       ← 18
17    var $dec1: int;                                   ← 21
18    g := g$in;                                        ← 15-30 generated: inoutEntry
19    i := 0;                                           ← 18
20    while (i < n)                                     ← 20-27
21      invariant i <= n;                               ← 22  check "loop invariant i_le"
22    {
23      $dec1 := n - i;                                 ← 21  generated: measure
24      assert $dec1 >= 0;                              ← 21  check "check measure_lb (…)"
25      if (i > 5) {                                    ← 24
26        goto outer$exit1;                             ← 24
27      }
28      assume 1 >= 0;                                  ← 25  (the callee's free requires)
29      call g := Inc(g, 1);                            ← 25
30      i := i + 1;                                     ← 26
31      assert (n - i) < $dec1;                         ← 21  check "check measure_decrease (…)"
32    }
33  outer$exit1:                                        ← 19-28
34    assert {:label "g_grew"} g >= (g$in + 1);         ← 29  check "assertion g_grew"
35  }
```

What each translation choice avoids:

| Strata | Boogie | Why |
|---|---|---|
| `const limit : int := 3` | `const limit: int;` plus `axiom limit == 3;` | Boogie constants have no value |
| `inout g` | input `g$in`, output `g`, first statement `g := g$in` | No globals and no `modifies` needed, and Ultimate's `old(g)` bug in entry procedures is avoided |
| `old g` | `g$in` | `old` of a parameter means nothing in Ultimate |
| `call Inc(inout g, 1)` | `call g := Inc(g, 1)` | Inputs are the `in` and `inout` arguments, outputs the `inout` and `out` ones, each in Strata's parameter order |
| `free requires [d_nonneg]` of `Inc` | `assume 1 >= 0;` before the call | Strata's caller assumes free preconditions **before** it checks the others; Ultimate assumes them only at the callee's entry, i.e. after the check |
| `exit outer` | `goto outer$exit1` and a label after the block | Ultimate's `break L` ignores `L`; `$exitN` makes the label unique even if sibling blocks share a name |
| `decreases int.sub(n, i)` | `$dec1 := n - i; assert $dec1 >= 0;` at the start of the body, `assert (n - i) < $dec1;` at its end | Ultimate has no `decreases`; these are the two checks of Strata's `insertLoopInvariantAsserts` |
| `var i : int := 0` inside the body | `var i: int;` at the top, `i := 0;` in place | Ultimate declares locals once per body; a declaration without a value becomes `havoc`, so in a loop it gets a fresh value in every iteration, as in Strata |
| `assert [g_grew]: …` | `assert {:label "g_grew"} …` | Ultimate allows attributes on `assert` |
| `requires [d_small]: …` | `requires d <= limit;`, the label only in the source map | Ultimate's grammar allows no attributes on contract clauses |
| `int.add`, `int.le`, … | `+`, `<=`, … | Same meaning in Ultimate |

### 5.1 The results

Automizer with `AutomizerBpl.xml` and `AutomizerBpl.epf` reports (`exchange-example/results.txt`):

```
PositiveResult [Line: 29]: assertion g_grew always holds
PositiveResult [Line: 22]: loop invariant i_le always holds
PositiveResult [Line: 21]: check measure_decrease (the decreases measure of the loop decreases) always holds
PositiveResult [Line: 25]: precondition d_small of Inc always holds
PositiveResult [Line: 21]: check measure_lb (the decreases measure of the loop is not negative) always holds
PositiveResult [Line: 9]: postcondition grows always holds
RESULT: Ultimate proved your program to be correct!
```

All lines are Strata lines, and all names are Strata labels. Ultimate also reports a derived loop invariant in Strata
names: `(i <= n && old(g) + 1 <= g) || (i <= 0 && 1 <= n && old(g) <= g)`.

**A failing variant.** `ExampleBroken.core.st` asserts `int.ge(g, int.add(old g, n))`, which fails when `n > 6`
because of the `exit`. Its counterexample (`exchange-example/ExampleBroken.trace.txt`, shortened) runs through the
loop six times and leaves it with the `exit`:

```
CounterExampleResult [Line: 29]: assertion g_grew can be violated
[L16]                  requires n > 0;
[L18]                  i := 0;
           VAL         [g=-1, i=0, n=7, old(g)=-1]
[L22]                  invariant i <= n;
[L20-L27]  COND TRUE   i < n
[L21]                  assert decreases >= 0;
           VAL         [decreases=7, g=-1, i=0, n=7, old(g)=-1]
[L24]      COND FALSE  !(i > 5)
[L25]                  assume 1 >= 0;
[L25]      CALL        call g := Inc(g, 1);
           VAL         [d=1, old(g)=-1]
[L7]                   free requires d >= 0;
[L8]                   requires d <= limit;
[L12]                  g := g + d;
[L25]      RET         call g := Inc(g, 1);
…
[L24]      COND TRUE   i > 5
[L29]                  assert g >= old(g) + n;
           VAL         [decreases=1, n=7, old(g)=-1]
```

What the backtranslator did here:
- **Names:** `g$in` is shown as `old(g)` and `$dec1` as `decreases`.
- **Hidden statements:** `g := g$in` and `$dec1 := n - i` are left out, because their lines are marked
  `generated`.
- **Locations:** every step has a Strata line.

**What stays Boogie:**
- statements are printed in Boogie syntax (`g := g + d`, `i > 5`);
- the `assume` that carries the callee's free precondition is visible, at the call's line.

## 6. Datatypes and recursive functions

Ultimate's Boogie has neither, and the obvious quantified axioms leave z3 unable to build a model. The exporter
therefore states only **ground facts** about the terms the program mentions, and rejects what those facts can't
decide soundly. `exchange-example/Dt.core.st`:

```
datatype List { Nil(), Cons(head : int, tail : List) };

rec function len (@[cases] xs : List) : int
{ if List..isNil(xs) then 0 else int.add(1, len(List..tail!(xs))) };

procedure P(x : int, b : bv W8, m : Map int int) {
  var l : List := Cons(x, Nil());
  assert [is_cons]: List..isCons(l);
  assert [head_x]: List..head!(l) == x;
  assert [len2]: len(Cons(1, Cons(2, Nil()))) == 2;
  assert [smod]: bv8.sMod(b, bv{8}(3)) == bv8.sMod(b, bv{8}(3));
  assert [divT]: int.divT(int.neg(7), 2) == int.neg(3);
  assert [upd]: (m[1 := 5])[1] == 5;
};
```

Exported (`exchange-example/Dt.bpl`; long lines cut):

```
function {:builtin "bvsrem"} $bvsrem8($x: bv8, $y: bv8): bv8;
function $abs($x: int): int { if $x >= 0 then $x else -$x }
function $divT($x: int, $y: int): int { if ($x >= 0 && $y >= 0) || ($x <= 0 && $y <= 0) then … }

type List;
function List$tag($x: List): int;
function List$size($x: List): int;
const Nil: List;
function Cons(head: int, tail: List): List;
function List$2E$2EisNil($x: List): bool;
function List$2E$2EisCons($x: List): bool;
function List$2E$2Ehead($x: List): int;
function List$2E$2Etail($x: List): List;
axiom List$tag(Nil) == 0 && List$2E$2EisNil(Nil) && !List$2E$2EisCons(Nil) && List$size(Nil) >= 0;

procedure lemma$len_terminates_0()
{
  assert {:label "len_terminates_0"} (forall xs$q0: List :: (0 <= List$tag(xs$q0) && … ));
}

function len(xs: List): int;

procedure P(x: int, b: bv8, m: [int]int)
{
  var l: List;
  assume List$tag(Cons(x, Nil)) == 1 && … && List$2E$2Ehead(Cons(x, Nil)) == x && … ;
  l := Cons(x, Nil);
  assume 0 <= List$tag(l) && List$tag(l) < 2 && … ;
  assert {:label "is_cons"} List$2E$2EisCons(l);
  …
  assert {:label "len2"} len(Cons(1, Cons(2, Nil))) == 2;
  assert {:label "smod"} $bvsrem8(b, 3bv8) == $bvsrem8(b, 3bv8);
  assert {:label "divT"} $divT(-7, 2) == (-3);
  assert {:label "upd"} m[1 := 5][1] == 5;
}

axiom len(Cons(1, Cons(2, Nil))) == 2;
```

**Datatypes:**
- **The declaration:** a datatype becomes an abstract type. Nullary constructors become constants, the other
  constructors functions; testers and selectors become uninterpreted functions, and `D$tag` numbers the
  constructors.
- **The facts:** before each statement, an `assume` (marked `generated: datatypeFacts`, hidden in traces) states
  what holds for each datatype term the statement mentions:
  - the tag;
  - the testers;
  - for a constructor application, its fields;
  - for any other term, that it equals the constructor its tag names, applied to its selectors.
- **Size:** `D$size` grows from a value to its fields, which refutes cyclic values such as a list that is its own
  tail.
- **Termination lemmas:** Strata writes these with `D..adtRank`; the exporter writes `D$size` instead and drops
  their quantified rank hypotheses, which can only make a lemma harder to prove.
- **Rejected:** quantifiers over a datatype that would need a value the program never mentions: an `exists` that
  must be proved, or a `forall` that is assumed (in `assume`, `requires`, axioms). Such quantifiers could give a
  false UNSAFE.

**Recursive functions:**
- **Uninterpreted:** `function len(xs: List): int;`, with no body, because Ultimate would expand it forever, and
  no defining axiom, because z3 finds no model for it.
- **Ground values:** each application to ground arguments is evaluated by Strata's own evaluator
  (`LExpr.evalCounted`) and stated as an axiom: `axiom len(Cons(1, Cons(2, Nil))) == 2;`. These axioms come last
  and need no scope check, because they are true facts about the function.
- **Termination lemmas** are kept as lemma procedures, so Strata's termination checks run.
- **Rejected:** any application to non-ground arguments. Unconstrained, `len(l)` could take values the real
  function can't, which could give a false UNSAFE.

**Operators that need helpers:**
- **`bv8.sMod`** is SMT `bvsrem`, which is how Strata's SMT encoding defines it, declared with `{:builtin}`, never
  `{:bvbuiltin}`.
- **`int.divT`/`int.modT`** (truncating) become helper functions with a body, which Ultimate expands. They are
  written with Strata's SMT definition.
- **Map updates** (`m[1 := 5]`) are native Boogie.

## 7. Names

Strata names may contain characters Boogie forbids (`List..isCons`, `x'`, `|any text|`) or clash with Boogie
keywords. `Names.lean` therefore rewrites each one reversibly:
- `A-Z a-z 0-9 _` are kept;
- every other character `c` becomes `$HH`, or `$UHHHHHH` above `0xFF`. For example, `.` becomes `$2E`, so
  `List..isCons` is `List$2E$2EisCons`;
- a keyword gets the suffix `$k`, so `old` becomes `old$k`.

An escaped name never contains `$` followed by a lower-case letter. Every name the exporter invents does, so the two
cannot clash:

| Name | Meaning |
|---|---|
| `g$in` | entry value of `inout g` |
| `x$v2` | second local named `x` in a procedure |
| `P$body` | body of `opaque` procedure `P` |
| `lemma$L` | procedure proving lemma `L` |
| `$dec1` | loop measure |
| `l$exit1` | end of block `l` |
| `B$t1`, `B$f1` | `branch` targets in CFG block `B` |
| `x$q0` | bound variable |
| `$abs`, `$divT`, `$bvadd8`, `$mapConst1` | helpers |
| `D$tag`, `D$size` | datatype helpers |

**Going back to Strata names:**
- The backtranslator takes Strata names from the source map's `procedures` and `globals` tables.
- Only for names not in those tables does it undo the rewriting itself (`StrataNames`), and it currently strips
  only `$k`, `$in`, `$body` and `$vN`. Bound variables therefore still appear as `x$q0` in counterexamples.
- If two variables of one program state get the same Strata name, each is shown as `name@L<line>`.

## 8. What the exchange does not carry

- **No version or handshake.** The plugin trusts that the exporter on the `PATH` belongs to the same branch. A
  mismatched exporter shows up as a malformed source map or as Boogie that doesn't parse, both reported as errors.
- **No Strata AST and no SMT terms.** Everything passes through Boogie text. The order of checks and the shape of
  formulas are whatever Ultimate's Boogie pipeline makes of that text.
- **No Strata verdicts.** The exporter never runs a solver. Strata's own results (`strata verify`) were compared
  separately, in `docs/strata-frontend/evaluation.md`.
- **No incremental use.** Each Ultimate run starts the exporter once per input file, and the exporter re-parses
  and re-checks the whole program.
- **Counterexample statements are Boogie syntax.** Only names, lines and hidden steps are translated back; the
  statement texts are not reprinted in Strata syntax.

## 9. Reproducing

```
cd trunk/source/StrataToBoogie && lake build strataToBoogie
export PATH=$PWD/.lake/build/bin:<Ultimate's bundled z3 directory>:$PATH

strataToBoogie Example.core.st Example.bpl; echo $?    # 0; writes Example.bpl and Example.bpl.map.json
Ultimate -tc trunk/examples/programs/regression/strata/AutomizerBpl.xml \
         -s  trunk/examples/programs/regression/strata/AutomizerBpl.epf -i Example.core.st
```

Detailed references:
- `trunk/source/StrataToBoogie/README.md`: the translation of every construct;
- `trunk/source/StrataCoreParser/README.md`: results and errors;
- `docs/strata-frontend/LIMITATIONS.md`: what is rejected, and why;
- `probe-rerun.md`: the study's Boogie probes, rerun on this branch. The study itself (`04-comparison.md`, the
  dialect differences with the probe behind each) is not part of this repository.
