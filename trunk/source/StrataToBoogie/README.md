# StrataToBoogie

A Lean exporter from Strata Core (`.core.st`) to Boogie (`.bpl`), for Ultimate Automizer. It parses and type-checks
the input with Strata's own code, so it accepts and rejects the same programs as `strata verify --type-check`. It then
writes Boogie in the dialect of Ultimate's parser (`BoogiePLParser`), together with a source map back to the Strata
file. The plan is in `docs/strata-frontend/PLAN.md`. This is step 1, the minimal subset.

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

## Translation (step 1)

- **Procedures.** Every procedure becomes a Boogie `procedure`. One with a body, structured or `cfg`, carries its
  body. A bodyless one is a contract-only declaration. Polymorphic and `opaque` procedures are rejected.
- **Parameters.** `out y` becomes a `returns` parameter. `inout g` becomes an input `g$in` and an output `g`, and the
  body starts with `g := g$in`. `old g` becomes `g$in`. In `requires`, `g` also becomes `g$in`.
- **Contracts.** `requires`, `ensures` and their `free` forms keep their order.
- **Calls.** `call P(a, inout b, out c)` becomes `call b, c := P(a, b)`. Before the call, each `free requires F` of `P`
  becomes `assume F[actuals/formals]`: Strata's caller assumes free preconditions, Boogie's does not.
- **Expressions.** `int` and `bool` literals and variables. `int.add/sub/mul/neg/le/lt/ge/gt` become operators.
  `int.div` and `int.mod` become `/` and `%`, which have the same Euclidean SMT meaning. `==`, `!=`, `!`, `&&`, `||`,
  `==>` and `<==>` are kept. `if c then a else b` is kept. `forall` and `exists` over `int` and `bool` are kept, and
  their triggers dropped. Anything else is rejected.
- **Locals.** All locals are hoisted to the top of the body, each with its own name. In its place, a declaration
  with a value becomes an assignment, and one without a value becomes `havoc`.
- **Statements.** Assignment, `havoc`, `assume`, and `assert` are kept. `assert` gets `{:label "name"}`, which
  Ultimate's grammar allows on `assert` and shows in its results. `if`/`else` and `if *` are kept.
- **Labelled blocks.** `l: { … }` and `exit l` become `goto l$exitN` and a label after the block, unique per
  procedure, and never `break`.
- **Loops.** `while` keeps its invariants, one `invariant` line each. `decreases m` becomes `$decN := m;
  assert $decN >= 0;` at the start of the body and `assert m < $decN;` at its end. This is what Strata's
  `insertLoopInvariantAsserts` checks.
- **`cfg` bodies.** A block becomes a label. `goto l` stays `goto l`. `branch c goto a else goto b` becomes
  `goto B$tN, B$fN;`, with `B$tN: assume c; goto a;` and `B$fN: assume !c; goto b;`. A `@[loopInvariant = (e)]`
  becomes an `assert` at the start of its block, and `return` stays `return`.
- **Rejected (exit 4).** Every declaration that is not a procedure: functions, constants, axioms, types, datatypes,
  `distinct` and lemmas. Also `cover`, lambdas, and types other than `int` and `bool`. A top-level block command is
  rejected as well.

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
| `x$v2`, `x$v3`, … | further locals named `x` in the same procedure (sibling scopes) |
| `$dec1`, … | measure of a loop at the start of an iteration |
| `l$exit1`, … | end of the labelled block `l` |
| `B$t1`, `B$f1` | the two targets of a `branch` in CFG block `B` |
| `x$q0`, … | variable bound by a quantifier (number = nesting depth) |

To undo the rewriting: drop a generated suffix (`$in`, `$vN`, `$exitN`, `$tN`, `$fN`, `$qN`, `$k`), then replace
each `$HH` and `$UHHHHHH` by its character.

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
| `RejectFunction`, `RejectCover` | exit 4 | | |
| `RejectTypeError`, `RejectParseError` | exit 1 | | |
