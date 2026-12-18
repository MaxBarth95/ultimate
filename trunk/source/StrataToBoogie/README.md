# StrataToBoogie

A Lean exporter from Strata Core (`.core.st`) to Boogie (`.bpl`), for Ultimate Automizer. It parses and type-checks
the input with Strata's own code, so it accepts and rejects the same programs as `strata verify --type-check`. It then
writes Boogie in the dialect of Ultimate's parser (`BoogiePLParser`), together with a source map back to the Strata
file. The plan is in `docs/strata-frontend/PLAN.md`. This covers steps 1 and 3: procedures, contracts, control flow,
and the top-level declarations they need.

## Build

Requirements: [elan](https://github.com/leanprover/elan). `lean-toolchain` pins `leanprover/lean4:v4.35.0`.

```
lake build            # builds .lake/build/bin/strataToBoogie
```

`lakefile.toml` requires Strata at `f4cb7326176c5fba373d7ee8f4a207147ca47157`. It also requires Strata-DDM and
plausible directly, so that `lake-manifest.json` pins the same revisions as Strata-CLI `0534f77`:

| Package | Revision |
|---|---|
| Strata | `f4cb7326176c5fba373d7ee8f4a207147ca47157` |
| StrataDDM | `65a27693f6c829ecca2e7f8a6f6955c1301988b1` |
| plausible | `4bdad1f417437e3331492708ce8320aec350280a` |

### Reusing an existing Strata build

Compiling Strata from scratch takes hours. If a Strata-CLI checkout that pins the same revisions is already built,
copy its packages before the first `lake build`:

```
mkdir -p .lake/packages
cp -a <Strata-CLI>/.lake/packages/{Strata,StrataDDM,plausible} .lake/packages/
lake build
```

Lake finds the checkouts at the pinned revisions and their up-to-date build artifacts, so it compiles only the files
of this package (about 30 s). The Strata-CLI copy carries a local edit of `Strata/lakefile.toml`, an extra
`StrataLeanVCGenFingerprint` library. Lake then warns `repository has local changes`. The warning is harmless. This
package does not import that module, so a fresh clone builds without the edit.

`.lake/` is ignored by the repository's root `.gitignore`.

## Usage

```
strataToBoogie <in.core.st> <out.bpl>
```

On success it writes two files:
- `out.bpl`, the Boogie program;
- `out.bpl.map.json`, an object from `.bpl` line numbers (1-based, as strings) to Strata ranges:

```json
{
  "2": {"endColumn":27,"endLine":5,"label":"loopSimple_requires_0","startColumn":3,"startLine":5},
  "4": {"endColumn":17,"endLine":8,"startColumn":3,"startLine":8}
}
```

Lines and columns are 1-based, and `endColumn` is exclusive. `label` gives the Strata label of an `assert`, a
`requires`/`ensures` clause, a loop invariant, or a measure check (`measure_lb`, `measure_decrease`). Every emitted
statement and every specification clause is on a line of its own. A line that the exporter generates, such as
`{`, a hoisted `var`, or a branch label, maps to the construct it belongs to.

Diagnostics go to stdout, one JSON object per line:

```json
{"kind":"type","message":"Procedure 'P': Impossible to unify int with bool.","range":{"endColumn":13,"endLine":6,"startColumn":3,"startLine":6},"severity":"error"}
```

`kind` is one of `syntax`, `type`, `unsupported` or `internal`. `range` is omitted when unknown.

### Exit codes

| Code | Meaning |
|---|---|
| 0 | Boogie and source map written |
| 1 | parse error (`syntax`) or type error (`type`) |
| 2 | wrong command line |
| 3 | internal error |
| 4 | construct outside the supported subset (`unsupported`), with its range |

## Translation (steps 1 and 3)

The exporter follows the execution semantics: calls enter the callee's body and loops are iterated. Ultimate's library
mode checks every procedure with a body, with its `requires` assumed.

- **Procedures.** A procedure with a body, structured or `cfg`, becomes a Boogie procedure with that body. A bodyless
  one is a contract-only declaration. An `opaque` procedure `P` with a body becomes two procedures: a contract-only
  `P`, which callers use, and `P$body` with the same contract and the body, which nothing calls and Ultimate verifies
  on its own. Polymorphic procedures are rejected.
- **Parameters.** `out y` becomes a `returns` parameter. `inout g` becomes an input `g$in` and an output `g`, and the
  body starts with `g := g$in`. `old g` becomes `g$in` everywhere (contract, body, loop invariants, call arguments).
  In `requires`, `g` also becomes `g$in`. Strata types `old` only on `inout` parameters and outside `requires`; the
  other uses are its type errors (exit 1).
- **Contracts.** `requires`, `ensures` and their `free` forms keep their order.
- **Calls.** Strata lists the arguments in the order of the callee's parameters. `call P(a, inout b, out c)` becomes
  `call b, c := P(a, b)`: the inputs are the `in` and `inout` arguments, the outputs the `inout` and `out` arguments,
  each in that order. Before the call, each `free requires F` of `P` becomes `assume F[actuals/formals]`: Strata's
  caller assumes free preconditions before it checks the others, Ultimate does not (study U1).
- **Declarations.** Each is emitted where it is, one per line:

  | Strata | Boogie |
  |---|---|
  | `type T;` (no parameters) | `type T;` |
  | `const c : T;` | `const c: T;` |
  | `const c : T := v;` | `const c: T;` and `axiom c == v;` |
  | `function f(x : int) : T;` (no body) | `function f(x: int): T;` |
  | `axiom [a]: e;`, also with parameters | `axiom e;` (parameters become `forall`) |
  | `distinct [d]: [a, b, c];` | `axiom a != b;`, `axiom a != c;`, `axiom b != c;` |
  | `lemma [L]: e;`, also with parameters | `procedure lemma$L() { assert {:label "L"} e; }`, never an axiom |

  **Axiom scope.** Strata applies an axiom or `distinct` only to the procedures and lemmas declared after it, Ultimate
  to the whole program. An axiom or `distinct` after the first procedure or lemma is therefore rejected (exit 4, at
  the axiom). Programs that declare every axiom first are exported as they are.
- **Expressions.** `int` and `bool` literals and variables, constants, and applications of declared functions.
  `int.add/sub/mul/neg/le/lt/ge/gt` become operators. `int.div` and `int.mod` become `/` and `%`, which have the same
  Euclidean SMT meaning. `==`, `!=`, `!`, `&&`, `||`, `==>` and `<==>` are kept. `if c then a else b` is kept.
  `forall` and `exists` over `int`, `bool` and declared types are kept, and their triggers dropped. Anything else is
  rejected.
- **Locals.** All locals are hoisted to the top of the body, each with its own name. In its place, a declaration
  with a value becomes an assignment, and one without a value becomes `havoc`, so a declaration inside a loop gets a
  fresh value in every iteration (study S2). Sibling blocks may declare the same name, even with different types.
- **Statements.** Assignment, `havoc`, `assume`, and `assert` are kept. `assert` gets `{:label "name"}`, which
  Ultimate's grammar allows on `assert` and shows in its results. `if`/`else` and `if *` are kept.
- **Labelled blocks.** `l: { … }` and `exit l` become `goto l$exitN` and a label after the block. `N` makes the label
  unique in the procedure, also when sibling blocks share a label (study E2). An `exit` may leave loops. A block that
  no `exit` leaves gets no label. `break` is never used (study E1).
- **Loops.** `while` keeps its invariants, one `invariant` line each. `decreases m` becomes `$decN := m;
  assert $decN >= 0;` at the start of the body and `assert m < $decN;` at its end. This is what Strata's
  `insertLoopInvariantAsserts` checks.
- **`cfg` bodies.** A block becomes a label. `goto l` stays `goto l`. `branch c goto a else goto b` becomes
  `goto B$tN, B$fN;`, with `B$tN: assume c; goto a;` and `B$fN: assume !c; goto b;`. A `@[loopInvariant = (e)]`
  becomes an `assert` at the start of its block, and `return` stays `return`.
- **Rejected (exit 4).** Functions with a body, `rec` functions, polymorphic functions and lemmas, functions with
  `requires`, types with parameters, type synonyms and datatypes (all step 4 or later); axioms after a procedure or
  lemma; `cover` (study S7), lambdas, and types other than `int`, `bool` and declared abstract types. A top-level
  block command is rejected as well.

## Identifiers

Strata names may contain characters that Boogie does not allow, such as `'`, `!`, `@`, or anything in `|…|`. They
may also clash with Boogie keywords or with the names the exporter generates. Each Strata name is therefore rewritten
by a reversible rule (`StrataToBoogie/Names.lean`):

1. `A-Z a-z 0-9 _` are kept, except a leading digit.
2. Every other character `c` becomes `$HH` (two upper-case hex digits) if `c < 0x100`, and `$UHHHHHH` (six upper-case
   hex digits) otherwise. For example, `x'` becomes `x$27`, `a.b` becomes `a$2Eb`, and `$` becomes `$24`.
3. If the result is a Boogie keyword or a bit-vector type name (`bv32`), it gets the suffix `$k`. For example, `old`
   becomes `old$k`.

An escaped name never contains `$` followed by a lower-case letter. Generated names always contain that, so they
cannot clash with a Strata name:

| Generated | Meaning |
|---|---|
| `x$in` | input copy of `inout x` |
| `x$v2`, `x$v3`, … | further locals named `x` in the same procedure (sibling scopes), or a parameter or local named like a constant |
| `P$body` | the body of the `opaque` procedure `P` |
| `lemma$L` | the procedure that proves lemma `L` |
| `$dec1`, … | measure of a loop at the start of an iteration |
| `l$exit1`, … | end of the labelled block `l` |
| `B$t1`, `B$f1` | the two targets of a `branch` in CFG block `B` |
| `x$q0`, … | variable bound by a quantifier (number = nesting depth) |

To undo the rewriting: drop a generated suffix (`$in`, `$vN`, `$exitN`, `$tN`, `$fN`, `$qN`, `$body`, `$k`) or the
prefix `lemma$`, then replace each `$HH` and `$UHHHHHH` by its character.

## Tests

```
tests/run_tests.sh .lake/build/bin/strataToBoogie            # compare with tests/expected/
tests/run_tests.sh .lake/build/bin/strataToBoogie --update   # rewrite tests/expected/
```

The script runs the exporter on each `tests/*.core.st`. It compares the exit code and the diagnostics
(`expected/<name>.out`) and, on success, the `.bpl` and the `.bpl.map.json` with the expected files. It exits
non-zero on any difference.

| Input | Expected exporter result | Automizer (`AutomizerBpl.xml`) | `strata verify` |
|---|---|---|---|
| `SimpleProc` (Strata `Examples/`) | `.bpl` | SAFE | 2/2 pass |
| `SimpleProcBroken` (second `ensures` wrong) | `.bpl` | UNSAFE | 1 pass, 1 fail |
| `LoopSimple` (Strata `Examples/`) | `.bpl` | SAFE (default settings and FPandBP) | 5/5 pass |
| `CFGSimple` (Strata `Examples/`) | `.bpl` | SAFE | 6/6 pass (`--vcgen symexec`) |
| `Calls` (`Strata-fork` CFG tests) | `.bpl` | UNSAFE (`Weak`); `Strong` alone SAFE | `four` pass, `next` fail |
| `Features` (rest of the subset) | `.bpl` | SAFE | 13/13 pass |
| `Names` (identifier escaping) | `.bpl` | SAFE | |
| `Params` (`inout`, `out`, `old`, mixed argument order) | `.bpl` | SAFE | 13/13 pass |
| `FreeRequires` (study s34a, bodyless callee) | `.bpl` | SAFE | 4/4 pass |
| `Opaque` (`P` and `P$body`, structured and `cfg`) | `.bpl` | SAFE | 4/4 pass (`--vcgen symexec`) |
| `Labels` (study s32a, s01a, nested exits) | `.bpl` | SAFE | 5/5 pass |
| `Locals` (study s31a, s31b, s36a) | `.bpl` | UNSAFE (`fresh_is_zero`) | `keeps_value` unknown, 2 fail, 3 pass |
| `Decls` (types, constants, functions, axioms, `distinct`, lemmas) | `.bpl` | SAFE | 5/5 pass |
| `Shadowing` (parameter or local named like a constant) | `.bpl` | SAFE | no goals |
| `RejectFunction` (function with a body), `RejectTypeParams`, `RejectCover` | exit 4 | | |
| `RejectAxiomAfterProc`, `RejectDistinctAfterProc`, `RejectAxiomAfterLemma` (study s30a-s30c) | exit 4 | | |
| `RejectOldInParam`, `RejectOldOutParam`, `RejectOldLocal`, `RejectOldRequires` (study s35b-s35e) | exit 1 | | |
| `RejectLabelNested`, `RejectLabelCfg` (study s32b, s32c) | exit 1 | | |
| `RejectTypeError`, `RejectParseError` | exit 1 | | |
