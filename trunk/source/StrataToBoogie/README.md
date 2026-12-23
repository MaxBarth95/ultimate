# StrataToBoogie

A Lean exporter from Strata Core (`.core.st`) to Boogie (`.bpl`), for Ultimate Automizer. It parses and type-checks
the input with Strata's own code, so it accepts and rejects the same programs as `strata verify --type-check`. It then
writes Boogie in the dialect of Ultimate's parser (`BoogiePLParser`), together with a source map back to the Strata
file. The plan is in `docs/strata-frontend/PLAN.md`. This covers steps 1, 3 and 4: procedures, contracts, control
flow, the top-level declarations they need, functions (also polymorphic ones), `int`/`real`/bit-vector arithmetic,
maps and quantifiers. For step 5, the source map also carries what Ultimate needs to report results in Strata terms:
the obligation of each check, and the Strata names of the Boogie identifiers. Step 6 adds datatypes (also recursive
and mutually recursive ones, without type parameters). Step 8 adds `rec` functions, applied to ground arguments only,
and rejects datatype quantifiers in assumptions that need a witness to be refuted.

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
- `out.bpl.map.json`, the source map: Strata ranges of the `.bpl` lines, and Strata names of the Boogie identifiers.

```json
{
  "lines": {
    "2": {"check":"precondition n_pos of Main","endColumn":27,"endLine":5,"label":"n_pos","startColumn":3,"startLine":5},
    "4": {"endColumn":17,"endLine":8,"generated":"inoutEntry","startColumn":3,"startLine":8}
  },
  "procedures": {
    "Main": {"kind":"procedure","line":4,"name":"Main","variables":{"g":{"kind":"inout","line":4,"name":"g"},"g$in":{"kind":"inoutEntry","line":4,"name":"g"},"x$v2":{"kind":"local","line":9,"name":"x"}}}
  },
  "globals": {
    "x": {"kind":"constant","line":2,"name":"x"}
  }
}
```

`lines` maps `.bpl` line numbers (1-based, as strings) to Strata ranges. Lines and columns are 1-based, and
`endColumn` is exclusive. Every emitted statement and every specification clause is on a line of its own. A line that
the exporter generates, such as `{`, a hoisted `var`, or a branch label, maps to the construct it belongs to. A line
may also carry:
- `label`: the Strata label of an `assert`, a `requires`/`ensures` clause, a loop invariant, or a measure check
  (`measure_lb`, `measure_decrease`);
- `check`: what the check on this line checks, as a noun phrase for result messages. Ultimate reports
  "`<check>` can be violated" or "`<check>` always holds":

  | Check | `check` |
  |---|---|
  | `assert [l]: e` | `assertion l` |
  | `ensures [l]: e` | `postcondition l` |
  | `requires [l]: e` of `P` (checked at each call) | `precondition l of P` |
  | loop invariant | `loop invariant l`, or `loop invariant` without a label |
  | `@[loopInvariant]` of CFG block `B` | `loop invariant of block B` |
  | `decreases m` | `check measure_lb (the decreases measure of the loop is not negative)`, `check measure_decrease (the decreases measure of the loop decreases)` |
  | precondition of a partial operator or function `f`, from `precondElim` | `check <label> (precondition of f)`, with the safety property if Strata names one, e.g. `check set_y_calls_Int.SafeDiv_0 (precondition of Int.SafeDiv: divisor is not zero)` |
  | `lemma L` | `lemma L`; a well-formedness lemma of `precondElim` like a precondition check |

  Free clauses are not checked and have none. Strata names unlabelled clauses itself (`Test_ensures_1`).
- `generated`: the statement on this line has no Strata counterpart, and Ultimate leaves it out of counterexamples:
  `inoutEntry` (`g := g$in` at the start of a body), `measure` (`$dec1 := m`, the measure at the start of an
  iteration), `datatypeFacts` (the `assume` of the [datatype facts](#step-6-datatypes) of the next statement) or
  `freeRequires` (the `assume` of a callee's free precondition before a call).

`procedures` maps each Boogie procedure to the Strata procedure or lemma it comes from (`kind` `procedure`,
`opaqueBody` for `P$body`, or `lemma` for `lemma$L`), with the line of its declaration, and maps its parameters and
local variables to their Strata names. `kind` is `in`, `out`, `inout` (the output of an `inout` parameter), `inoutEntry`
(its input copy `g$in`, i.e. Strata's `old g`), `local`, or `measure` (`$decN`, Strata name `decreases`); `line` is the
line of the declaration (the procedure's line for parameters). `globals` maps constants and functions (`kind`
`constant`, `function`, and for datatypes `constructor`, `tester`, `selector`) to their Strata names. Names that Strata's passes generate (monomorphized copies) are there
too, and the helpers of the exporter (`$abs`, `$bvadd8`, ...) are not.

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
| 4 | construct outside the supported subset (`unsupported`), with its range. By the design rule in `docs/strata-frontend/PLAN.md`, "Who supports what", exit 4 is only for constructs that Strata cannot verify either: since step 13 that is a `spec separation(h)` contract, and defensive cases not expected after Strata's type check. On the corpus no program gets exit 4 (step 14). What Ultimate does not support is rejected by the plugin. `--all-unsupported <in.core.st>` lists every refused construct of a program instead of the first and writes nothing (`docs/strata-frontend/census.md`). Heap-API programs are exported since step 13 (see "The heap API" below) |

### Debugging

If the environment variable `STRATA_TO_BOOGIE_DUMP` names a file, the exporter writes the Strata program to it as
Strata's passes (`precondElim`, `monomorphizeFunctions`, ...) leave it, that is, the program that is then exported.

## Translation (steps 1, 3, 4 and 6)

The exporter follows the execution semantics: calls enter the callee's body and loops are iterated. Ultimate's library
mode checks every procedure with a body, with its `requires` assumed.

- **Procedures.** A procedure with a body, structured or `cfg`, becomes a Boogie procedure with that body. A bodyless
  one is a contract-only declaration. An `opaque` procedure `P` with a body becomes two procedures: a contract-only
  `P`, which callers use, and `P$body` with the same contract and the body, which nothing calls and Ultimate verifies
  on its own. A polymorphic procedure keeps its type parameters, `procedure P<a>(x: a)` (step 11), which the plugin
  rejects. A top-level block command, a procedure without a name in Strata, becomes `procedure {:strata_block}
  $block1()` and is verified like any procedure (`TopLevelBlock`).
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
  to the whole program. Since step 10 the exporter writes every axiom and `distinct` in Strata's order, marked
  `{:strata_axiom}` or `{:strata_distinct}`. The plugin rejected one after the first procedure or lemma (up to
  step 9 the exporter did, with exit 4, at the axiom); since task C it gives it Strata's scope instead
  (`docs/strata-frontend/AXIOM-SCOPE.md`).
- **Expressions.** `int`, `bool`, `real` and bit-vector literals and variables, constants, and applications of
  declared functions. `==`, `!=`, `!`, `&&`, `||`, `==>` and `<==>` are kept. `if c then a else b` is kept. The
  operators of each type are described in [Step 4](#step-4-functions-arithmetic-maps-quantifiers). Anything else is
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
  becomes an `assert` at the start of its block, and `return` stays `return`. As Strata's `cfgLoopElim` does, the
  `loopInvariant` annotations of a block that the entry does not reach are dropped first: no execution checks or
  assumes them (`CfgDeadInvariant`). On a reachable block, an annotation that is not an expression
  (`@[loopInvariant = "y >= 0"]`) is an error with Strata's message (exit 1).
- **Lambdas and function-typed values** (step 13). The type `A -> B` is the marked type `arrow A B`. A lambda
  `fun z : int => z + y` inside `forall k` becomes a function `$lambdaK` whose parameters are the bound variables
  around it (`$c0`, ...) and the program variables it reads (`$v0`, ...), with a defining axiom:

  ```
  function {:strata_lambda} $lambda1($v0: int): arrow int int;
  axiom {:strata_lambda_def "$lambda1"} (forall $v0: int, $x$z: int :: $apply($lambda1($v0), $x$z) == ($x$z + $v0));
  ```

  and the lambda itself becomes `$lambda1(y)`. Applying a function-typed value is `$apply(f, x)` (marked
  `{:strata_apply}`), once per argument. A function used as a value, or applied to fewer arguments than it takes,
  is its eta-expansion, which is lifted the same way; one applied to more (a datatype field of function type,
  applied) is applied with `$apply` to the rest. The plugin rejects them.
- **The heap API** (step 13). A program that uses Strata's hosted heap vocabulary (`Heap`, `Ref`, `Field`, ...)
  without declaring it is read as `strata verify --heap-api on` reads it: Strata elaborates the heap to ordinary
  Core datatypes and functions, which are exported as any others (their lambdas, parametric types and datatype
  quantifiers are then rejected by the plugin). Strata's own refusals stay: its heap well-formedness errors are
  exit 1, a `spec separation(h)` contract, which `strata verify` refuses too, is exit 4.
- **Rejected (exit 4).** Since step 13, only what `strata verify` refuses as well (`spec separation(h)`), and the
  defensive cases listed in `docs/strata-frontend/LIMITATIONS.md`.
- **Strata's own types, operators and literals** (step 12): strings, regular expressions, sequences, sets, map
  operations other than `select`, `update` and `const`, and any other operator of Strata's factory without a Boogie
  counterpart. Each is an uninterpreted declaration with a marker that names it exactly, declared at the top with the
  helpers: `type {:strata_type "string"} string;`, `function {:strata_op "Str.Length"} $strata$Str$2ELength($x0:
  string): int;` (with the factory's signature and type parameters), and for a literal a constant, `const
  {:strata_string "smt", 97, 98} $lit1: string;` (the carrier and the elements). The plugin rejects them. This names
  Strata's operators instead of mapping them to SMT-LIB's, so a reader of the Boogie that interprets them has to
  follow Strata's definitions (`Strata/Languages/Core/Factory.lean`).
- **Written, and rejected by the plugin** (`StrataSupportChecker`, steps 10 and 11): polymorphic procedures, lemmas
  and functions, types and datatypes with parameters, as Boogie type parameters; `cover`, as
  `assume {:strata_cover "l", b} true;`; quantifiers over datatypes that need a witness (step 6 and step 8, below);
  applications of `rec` functions to arguments that are not ground, and ground applications whose value Strata's
  evaluator does not reach (step 8, below); axioms after a procedure or lemma (also after a check that Strata
  generates, see below).

### Step 4: functions, arithmetic, maps, quantifiers

**Strata's passes.** After type checking, the exporter runs Strata's own passes, in the order of `strata verify`:
`eraseAscriptions`, `termCheck`, `precondElim` and `monomorphizeFunctions`. What they generate is exported like the
rest of the program:
- `precondElim` turns the preconditions of partial operators (`int.safeDiv`, `bv8.safeAdd`, …) and of functions with
  `requires` into `assert`s before the statement that uses them. A check inside `&&`, `||`, `==>` or `if` is guarded
  by the condition that makes it reachable (study U3). For each function body and axiom it adds a well-formedness
  lemma (`f_body_calls_…`), which becomes a lemma procedure.
- `termCheck` adds the termination lemmas of each `rec` function (`f_terminates_0`, …), before the `rec` block. They
  become lemma procedures (see [Step 8](#step-8-rec-functions)).
- `monomorphizeFunctions` copies each polymorphic function for the types it is used at (`$__mono#id#int`). It
  requires monomorphic procedures and lemmas, so it is skipped for a program with a polymorphic procedure or lemma
  (also a lemma that Strata generates for a polymorphic `rec` function, or one with partial operators in its body),
  and the program is exported with its type parameters (step 11). It is skipped too when it fails.
- A `cfg` block's `@[loopInvariant]` is turned into an `assert` before `precondElim`, which refuses them.

Strata's lemmas count for the axiom scope rule: an axiom after a function with a generated lemma is not applied to
that lemma (`docs/strata-frontend/AXIOM-SCOPE.md`).

**Functions.**
- A function with a body becomes a Boogie function with that body; `requires` is checked at the call sites (above),
  not emitted. A function without parameters becomes a constant with a defining axiom.
- A `rec` block (also mutual) becomes uninterpreted functions, with the values of their ground applications as
  axioms; see [Step 8](#step-8-rec-functions).
- A recursive Boogie function body is never emitted: Ultimate expands a function with a body at each use, which
  overflows its stack for a recursive one (study C2).

**Integers and reals.** `int.add/sub/mul/neg/le/lt/ge/gt` and their `real` counterparts become operators, and
`real.div` becomes `/`. `int.div`/`int.mod` and `int.safeDiv`/`int.safeMod` become `/` and `%` (Euclidean in both).
Truncating division uses helper functions with Strata's SMT encoding (`divT(a,b) = ite(a*b >= 0, q, -q)` with
`q = div(|a|,|b|)`, `modT(a,b) = a - b*divT(a,b)`), written without the product:

```
function $abs($x: int): int { if $x >= 0 then $x else -$x }
function $divT($x: int, $y: int): int { if ($x >= 0 && $y >= 0) || ($x <= 0 && $y <= 0) then $abs($x) / $abs($y) else -($abs($x) / $abs($y)) }
function $modT($x: int, $y: int): int { if $y == 0 then $x else if $x >= 0 then $abs($x) % $abs($y) else -($abs($x) % $abs($y)) }
```

A `real` literal becomes a decimal (`2.5`) if it has one, else a quotient (`(1.0 / 3.0)`).

**Bit-vectors.** `bvN` stays `bvN`; literals become `5bv8`. Each operator becomes a function with Ultimate's
`{:builtin}` attribute (never `{:bvbuiltin}`, which Ultimate ignores, study U2), declared once per width:

```
function {:builtin "bvadd"} $bvadd8($x: bv8, $y: bv8): bv8;
function {:builtin "bvslt"} $bvslt8($x: bv8, $y: bv8): bool;
function {:builtin "sign_extend"} {:indices 8} $sign_extend8($x: bv8): bv16;
```

The `safe` forms map to the plain operator (their checks are `assert`s). `sMod` and `safeSMod` become `bvsrem`, which
is what Strata's SMT encoding uses (study E4). `bvN.concat` becomes `++`. `bvN.extract_hi_lo` becomes `e[hi+1:lo]`:
Boogie's upper bound is exclusive, Strata's inclusive (study s44). The overflow predicates (`bv8.sAddOverflow`, …)
become helper functions with a body written with these builtins (`$bvSAddOverflow8`, …). `bvN.toUInt` becomes
`{:builtin "bv2nat"} $bv2natN`. `bvN.toInt`, the signed value, is a helper with a body over it,
`$sbv2intN(x) = if x[N:N-1] == 1bv1 then $bv2natN(x) - 2^N else $bv2natN(x)`. `as_bvN` is an uninterpreted
`$int2bvN` with the axiom `$bv2natN($int2bvN(x)) == x % 2^N`, which defines it since `bv2nat` is injective; Ultimate's
SMT layer has no `int2bv` (step 11, `BvConversions`; the axiom is quantified, and in larger programs Ultimate can
time out).

**Maps.** `Map K V` becomes `[K]V`, `select` `m[k]`, `update` `m[k := v]`, and `n[k] := v` `n := n[k := v]`.
`const(v)` becomes a function with Ultimate's `{:const_array}` attribute, one per map type:

```
function {:const_array} $mapConst2($x: int): [int]int;
```

Strata's SMT encoding does not use the array theory by default, so it cannot prove map extensionality; Ultimate can
(study s37a).

**Quantifiers.** `forall` and `exists` are kept, with their triggers as `{ … }` groups. A trigger group is dropped
unless each of its terms applies a function without a Boogie body or selects from a map, and it mentions the
quantifier's own variable: Ultimate expands functions with a body, and a pattern must mention the variable it binds.
Dropping a trigger never changes the meaning.

**Types.** Type synonyms are expanded. Declared abstract types are kept.

### Step 6: datatypes

Ultimate's Boogie has no datatypes, and its SMT layer (`Boogie2SMT`) does not declare SMT-LIB datatypes, although
its SMT library could. A datatype becomes an abstract type with uninterpreted functions:

```
datatype List { Nil(), Cons(head : int, tail : List) };
```
```
type List;
function List$tag($x: List): int;
const Nil: List;
function Cons(head: int, tail: List): List;
function List$2E$2EisNil($x: List): bool;
function List$2E$2EisCons($x: List): bool;
function List$2E$2Ehead($x: List): int;
function List$2E$2Etail($x: List): List;
function List$size($x: List): int;
axiom List$tag(Nil) == 0 && List$2E$2EisNil(Nil) && !List$2E$2EisCons(Nil) && List$size(Nil) >= 0;
```

A nullary constructor is a constant, the others are functions. The safe selector `List..head` and the unsafe
`List..head!` are the same function: `precondElim` has already written the check of the safe one (`List..isCons(l)`)
as an `assert` (study S4). `D$tag` numbers the constructors; a datatype with one constructor has none. `D$size` is
the height of a value, counting the fields of the block's own types; only a block with such fields has it. The facts
say no more about it than Strata's rank axioms say about its `D..adtRank` (`>= 0`; greater than each such field; at
least 1 for a constructor with such a field), so that it can stand for `D..adtRank` in termination lemmas (step 8);
hence `List$size(Nil) >= 0`, not `== 0`. A mutual
block declares all its types first. A datatype with type parameters (step 11) becomes `type {:strata_datatype} Pair
a;` with polymorphic functions, `function {:strata_constructor} MkPair<a>(fst: a, snd: a): Pair a`, and its nullary
constructors are functions too (`Nil<a>(): List a`, applied as `Nil()`). It gets no facts, and the plugin rejects it:
Strata's `monomorphizeFunctions` copies functions only.

**No quantified axioms.** The obvious axiomatisation (`forall h, t :: head(Cons(h, t)) == h`, exhaustiveness for
every value) makes the constructors injective, so it has no finite model, and z3 cannot answer a satisfiable query
with it. Measured on hand-written Boogie (`PLAN.md`, step 6): apart from an enum, which has a finite model, every
program with a counterexample ended with "unable to determine feasibility" after 60-90 s, and the correct ones ran
z3 out of memory or into Ultimate's timeout.

**Facts instead.** What the datatype means is assumed only for the terms the program mentions. While the exporter
prints an expression, it collects a fact about each datatype term `t` (not built by a constructor), and about each
constructor application:

| Term | Fact |
|---|---|
| `t` of datatype `D` with constructors `C0`, ..., `Ck` | `0 <= D$tag(t) && D$tag(t) < k+1`, and for each `i`: `(isCi(t) <==> D$tag(t) == i)` and `(isCi(t) ==> t == Ci(sel1(t), ...) && D$size(t) > E$size(selj(t)) && ... && D$size(t) >= 1)` for each field `selj` of a type `E` of the block (`>= 1` only if `Ci` has such a field); and `D$size(t) >= 0` |
| `t` of a datatype with one constructor `C` | `isC(t) && t == C(sel1(t), ...)`, and the sizes as above |
| `t` of an enum `D` (no constructor has fields) | `t == C0 \|\| ... \|\| t == Ck`; the axioms give the constants' tags, testers and sizes |
| `t` as above, with a field `f` of a finite datatype (an enum, or fields of `bool`, bit vectors and finite datatypes) | also the facts about `f(t)`, and so on: a claim can need that `f(t)` is one of its values without mentioning it (`b == MkBox(Red) \|\| b == MkBox(Green)`). Fields with infinitely many values are not followed; following them made the facts of a record with 20 `Option` fields take 12 s instead of 3 s |
| `C(a1, ..., an)`, the `i`th constructor | `D$tag(C(...)) == i && isC(C(...)) && !isC'(C(...)) && ... && sel1(C(...)) == a1 && ...`, and `D$size(C(...)) >= 0 && D$size(C(...)) > E$size(aj)` for each `aj` of a type `E` of the block |

For a list:

```
assume 0 <= List$tag(l) && List$tag(l) < 2 && (List..isNil(l) <==> List$tag(l) == 0) && (List..isCons(l) <==> List$tag(l) == 1)
  && (List..isNil(l) ==> l == Nil)
  && (List..isCons(l) ==> l == Cons(List..head(l), List..tail(l)) && List$size(l) > List$size(List..tail(l)) && List$size(l) >= 1)
  && List$size(l) >= 0
  && List$tag(Cons(1, l)) == 1 && !List..isNil(Cons(1, l)) && List..isCons(Cons(1, l)) && List..head(Cons(1, l)) == 1
  && List..tail(Cons(1, l)) == l && List$size(Cons(1, l)) >= 0 && List$size(Cons(1, l)) > List$size(l);
assert l != Cons(1, l);
```

(on one line in the output, and with escaped names). The facts of a constructor application imply those of a term, so
the application can be the witness of an `exists` or instantiate a quantified assumption.

The facts are placed where the terms are evaluated:
- before a statement (assignment, `assume`, `assert`, call, `if`, a CFG `branch`): `assume <facts>;`, a line with
  `generated: datatypeFacts`, which Ultimate leaves out of counterexamples;
- a loop's guard, invariants and measure: before the loop and at the end of its body, the two ways to the loop head;
- a contract clause `P` with facts `F`: `free requires F; requires F ==> P;` (the same for `ensures`), so the clause
  is assumed with its facts and checked under them; a free clause becomes `free requires F && P`;
- a term that mentions a quantified variable `x`: the facts guard the quantifier's body, `forall x :: F ==> B` and
  `exists x :: F && B`;
- `axiom`, `distinct` and a constant's value: an `axiom` with the facts;
- a call of a function with a body: the facts of the body, with the arguments for the parameters, because Ultimate
  expands the body there.

The facts are written out, not functions with a body: Ultimate expands those, and the expanded statements would no
longer be hidden in counterexamples.

**Soundness.** Each fact holds in Strata's semantics, where a datatype is SMT-LIB's term algebra (a selector of another
constructor has an arbitrary value, as in SMT-LIB), `D$tag` is the index of the constructor and `D$size` the height.
Assuming a true formula, or guarding a checked formula by it, keeps the program's meaning in that model. So a program
that Automizer proves correct is correct in Strata's semantics. The axioms of the nullary constructors belong to the
type, not to the user's axioms: they hold in every model, and only declarations after the datatype can mention its
constructors, so Strata's axiom scope does not apply to them.

**Completeness.** Acyclicity follows from the sizes for every cycle among the terms a statement mentions:
`l == Cons(1, l)`, `l == Cons(1, Cons(2, l))`, `List..tail(l) == l` and cycles through a mutual block all give
`size(t) > size(t)` (regressions `dt_acyclic`, `dt_acyclic_deep`). Also covered (`dt_claims`, `dt_nested_enum`,
`dt_quant_allowed`): quantified claims over all values, distinct constructor applications with free arguments,
selectors of selectors, values in maps, results of uninterpreted functions, functions with a body, instances of
quantified assumptions, `exists` in assumptions, and a field of a finite datatype that no statement mentions.
Counterexamples do not show values of datatype variables.

**Quantifiers that need a witness: rejected.** Since step 10 the plugin applies this rule
(`StrataSupportChecker`), on the Boogie, with the datatypes marked `{:strata_datatype}`; up to step 9 the exporter
did. To prove `exists k :: List..isCons(k) && List..head!(k) == x`, the
solver needs a witness, `Cons(x, Nil)`, but the facts say nothing about terms the program does not mention, so
Automizer would report a counterexample that no real list has (`strata verify` says unknown). In the same way, after
`assume forall k : List :: List..isCons(k) ==> List..head!(k) != x`, which no real list satisfies but only the
unmentioned `Cons(x, Nil)` refutes, the code stays reachable for Automizer, and `assert false` gets a false
counterexample (this was regression `dt_assume_vacuous` of step 6, now `PluginDatatypeAssumeVacuous`).

A quantifier whose bound variable's type mentions a datatype is therefore rejected
- where it has *existential force* in a formula that is **proved**: an `exists` in positive or a `forall` in negative
  polarity (step 6);
- where it has *universal force* in a formula that is **assumed**: a `forall` in positive or an `exists` in negative
  polarity (step 8).

Polarity starts positive, flips under `!` and on the left of `==>`, stays under `&&`, `||`, the right of `==>` and a
quantifier, and becomes *both* (either quantifier is rejected) under `<==>`, `==`, the condition of an `if`, and as
an argument of a function. Where each formula is:

| Formula | Proved | Assumed |
|---|---|---|
| `assert`, loop invariant, CFG `loopInvariant`, lemma | yes | no (see below) |
| `assume`, `axiom`, `free requires`, `free ensures` | no | yes |
| `requires` of a procedure with a body (also `opaque`) | yes, at the calls | yes, by the body |
| `requires` of a procedure without a body | yes, at the calls | no |
| `ensures` of a procedure with a body | yes, by the body | no (see below) |
| `ensures` of an `opaque` procedure | yes, by `P$body` | yes, by callers of `P` |
| `ensures` of a procedure without a body | no | yes, by callers |
| assigned values, call arguments, branch and loop conditions, measures, constant values, function bodies (Ultimate expands a body at each use) | both polarities | |

An assumption here is a formula whose falsity makes the code after it unreachable. Execution also continues past an
`assert`, an invariant or the `ensures` of a procedure with a body only where it holds, but these are checked: if one
is false in some real execution, that execution violates it, so the program is UNSAFE whatever comes after. An
`exists` in an assumption is accepted: Automizer keeps going past `assume exists k :: F(k)` exactly when it cannot prove
`forall k :: !F(k)`, which is the claim of `assert forall k :: !F(k)`, a positive `forall` that is accepted. The check
runs on the Strata program after its passes (so it also sees the checks `precondElim` adds), not on the facts the
exporter adds, and not on the hypotheses about rank functions that step 8 drops from termination lemmas. The rule is
syntactic: an `exists` is rejected even when the program mentions a witness (`PluginDatatypeExistsMentioned`).

### Step 8: `rec` functions

Since step 10, the definition is exported as well, as `axiom {:strata_rec_def "f"} (forall ...)` after the block,
and the function is marked `{:strata_rec}`. The plugin drops the definition and rejects what the text below calls
rejected; the values of ground applications are marked `{:strata_rec_value}`, and those the evaluator does not
compute `{:strata_rec_no_value "why"}` (`docs/strata-frontend/EXCHANGE.md` §2.4). The rest of this section describes
the encoding up to step 9, which is what Ultimate still gets.

A `rec` block (also mutual) declares each function without a body and without a defining axiom:

```
rec function fib (n : int) : int
  decreases n
{ if int.le(n, 1) then n else int.add(fib(int.sub(n, 1)), fib(int.sub(n, 2))) };
procedure P() { assert [fib14]: fib(14) == 377; };
```
```
procedure lemma$fib_terminates_0()
{
  assert {:label "fib_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 1)) ==> (0 <= (n$q0 - 1))));
}
...
function fib(n: int): int;

procedure P()
{
  assert {:label "fib14"} fib(14) == 377;
}

axiom fib(14) == 377;
```

**Why not the definition.** A Boogie body is expanded by Ultimate at each use, which overflows its stack for a
recursive one (study C2). A defining axiom `forall n :: fib(n) == body` (commit `92ce61a1e3`, guarded by the
termination lemmas) gives correct verdicts, but z3 builds no model for it, so every satisfiable query runs into the
solver timeout: the twins of study s39c and s39d took 90-220 s, s39d under FPandBP ran z3 out of memory, and on
Strata's corpus 26 of the 27 exported programs that apply a `rec` function timed out (`PLAN.md`, step 4;
`docs/strata-frontend/evaluation.md`, question 1). A Dafny-style fuel encoding did not help; bounded unrolling gives
a false UNSAFE for claims that need more unfoldings.

**Ground applications.** For each application `f(c1, ..., cn)` whose arguments are closed (no program or bound
variable), the exporter computes the value with Strata's own evaluator (`Lambda.LExpr.evalCounted`), on the program
after Strata's passes, with the factory Strata's concrete interpreter uses (`Core.Program.run`, every non-recursive
function with a body unfolded). The value `v` becomes `axiom f(c1, ..., cn) == v;` at the end of the output, after
the datatype facts of `v` if it is a datatype term. The arguments are printed as written: `sum(2 + 3) == 15`, and a
nested application gets its own axiom (`fib(4) == 3`, `sum(fib(4)) == 6`).
- **Sound.** The value follows from `f`'s defining equations at the finitely many points the evaluation visits, so
  every function that satisfies the definition has it, whatever `f` does elsewhere. Strata's verifier simplifies
  obligations with the same evaluator. An axiom is never part of a counterexample, so it is hidden in traces, and it
  is closed, so its place does not matter (an `assume` at each use would have to be repeated in loops).
- **`requires`.** `precondElim` guards the body (`if pre then body else f$unguarded(x)`) and puts an `assert` of the
  precondition before the use. If the precondition is false at the arguments (evaluated on the original
  `requires`), no axiom is written: Strata's value there is the uninterpreted `f$unguarded(c)`, and an
  uninterpreted `f(c)` is the same (`RecRequires`).
- **Rejected (exit 4)** when the evaluator does not reach a value: more than 1,000,000 steps or 20,000 nested calls
  (`PluginRecFuel`), or it stops at an uninterpreted function or at a call whose precondition fails
  (`PluginRecStuck`).

**Any other application is rejected** (exit 4): to arguments with variables, also inside a function body, a
quantifier, a contract or an axiom (`PluginRecSymbolic`, `PluginRecSymbolicFunction`). The uninterpreted `f` can
take values the real one never takes: `assert sum(n) >= 0` would get a counterexample, and `assume sum(n) == -1`
would not cut off the code after it. A trigger group that mentions a `rec` function is dropped (triggers do not
change the meaning). Also rejected: `rec` functions marked unverified (Strata checks no termination, so the
definition may have no model and Strata's verdicts hold vacuously), and `rec` functions without parameters.

**Termination and well-formedness lemmas** of the block are exported as lemma procedures. Strata states them over
abstracted calls, so they do not mention the block's functions. A lemma that still applies a function of the block
symbolically, or abstracts a call as a function-typed variable (`f_fn`), is rejected. For a structural measure
(`@[cases]`), `termCheck` states the lemma as

```
forall xs :: (forall x :: adtRank(x) >= 0) ==> (forall h, t :: adtRank(t) < adtRank(Cons(h, t))) ==>
             (forall x :: !isNil(x) ==> adtRank(x) >= 1) ==> !isNil(xs) ==> adtRank(tail(xs)) < adtRank(xs)
```

The hypotheses are datatype `forall`s in negative polarity, which the witness rule rejects (they were 83 of the 89
datatype-witness rejections of step 7). The exporter drops every hypothesis that is a quantifier mentioning a rank
function, and writes Strata's rank function `D..adtRank` as `D$size`:

```
assert (forall xs$q0: List :: (<facts of xs$q0 and List..tail(xs$q0)> ==> ((!List..isNil(xs$q0)) ==>
         (List$size(List..tail(xs$q0)) < List$size(xs$q0)))));
```

- **Sound.** Dropping a hypothesis can only make the lemma harder to prove. Strata's lemma holds for every rank
  function that satisfies its rank axioms; take any such function as `D$size`: in the term algebra it satisfies every
  fact the exporter states about `D$size` (`>= 0`, greater than each field of the block's types, at least 1 for a
  constructor with such a field), since these are instances of the rank axioms. This is why the nullary constructors
  get `D$size(C) >= 0` and not `== 0`, which the rank axioms do not give. So the Boogie lemma implies Strata's.
- **Complete enough.** Strata's lemma is valid exactly when the argument of the recursive call is a proper subterm of
  the parameter on the call's path (or a constructor without such fields, which `termCheck` writes as rank `0`).
  Such an argument is a chain of selectors of the parameter, and the facts of each term in the chain give the
  decrease. A lemma that is false gets a real counterexample (`rec_terminates_structural_wrong`).
- A rank function of a datatype whose block is not recursive (no `D$size`) stays an uninterpreted function.

Regression files (`trunk/examples/programs/regression/strata`; each under 4 s in the suite, with both settings): `s39c_rec_ground` and
`s39d_rec_ground` (the study's `rec` programs with ground calls; SAFE), `rec_ground_wrong` (a wrong ground value;
UNSAFE), `s39a_rec_nonterminating` (`int` measure that does not decrease) and `rec_terminates_structural_wrong`
(structural recursion on a non-subterm; UNSAFE at the termination lemma, where `strata verify` says unknown).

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
| `$abs`, `$divT`, `$modT` | helpers for truncating division |
| `$bvadd8`, `$bvslt8`, `$sign_extend8`, `$bv2nat8`, … | bit-vector builtins, one per operator and width |
| `$bvSAddOverflow8`, … | bit-vector overflow predicates |
| `$mapConst1`, … | constant map of one map type |
| `D$tag` | number of the constructor of a value of datatype `D` |
| `D$size` | height of a value of datatype `D` of a recursive block |

Strata's passes generate names too, which are escaped like any other: `f$24unguarded` (`f$unguarded`, the value of `f`
outside its precondition), `$24__mono$23id$23int` (`$__mono#id#int`, a monomorphized copy), and the lemmas
`f_body_calls_Int.SafeDiv_0`, `f_terminates_0` and `init_calls_…` labels.

To undo the rewriting: drop a generated suffix (`$in`, `$vN`, `$exitN`, `$tN`, `$fN`, `$qN`, `$body`, `$k`) or the
prefix `lemma$`, then replace each `$HH` and `$UHHHHHH` by its character. The plugin (`StrataNames`) currently drops
only `$k`, `$in`, `$body` and `$vN`, so quantified variables still show as `x$q0` in counterexamples, and labels keep
`$exitN`. The identifier table of the source map (`procedures`,
`globals`) records the Strata name of each procedure, parameter, local, constant and function, so Ultimate does not
have to guess; it falls back on this rule only for names that are not in the table.

## Tests

```
tests/run_tests.sh .lake/build/bin/strataToBoogie            # compare with tests/expected/
tests/run_tests.sh .lake/build/bin/strataToBoogie --update   # rewrite tests/expected/
```

The script runs the exporter on each `tests/*.core.st`. It compares the exit code and the diagnostics
(`expected/<name>.out`) and, on success, the `.bpl` and the `.bpl.map.json` with the expected files. It exits
non-zero on any difference.

Since step 10, a `Plugin*` test is a program that the exporter writes, with its markers, and that the plugin
rejects (`StrataSupportChecker`); its regression twin `trunk/examples/programs/regression/strata/unsupported_*.core.st`
checks the rejection. Since step 13, every remaining `Reject*` test is a program that Strata itself refuses (a parse
or type error, or an error of Strata's passes), which the exporter reports with exit 1.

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
| `Functions` (bodies, `requires`, polymorphic functions, nullary function) | `.bpl` | UNSAFE (`set_y_calls_Int.SafeDiv_0`) | 5 pass, `set_y_calls_Int.SafeDiv_0` fail |
| `Arith` (`int`, `divT`/`modT`, `real`) | `.bpl` | SAFE | 4/4 pass |
| `Bitvectors` (every operator, overflow predicates, `toUInt`, extract, concat) | `.bpl` | UNSAFE (`init_calls_Bv32.SafeAdd_0`) | 2 pass, `init_calls_Bv32.SafeAdd_0` fail |
| `Maps` (select, update, `const`, nested maps, map assignment) | `.bpl` | SAFE | 1/1 pass |
| `Quantifiers` (triggers kept and dropped) | `.bpl` | SAFE | `ex` unknown, 1 pass |
| `Datatypes` (enum, record, list, mutual block; testers, selectors, `head!`) | `.bpl` | SAFE | 9/9 pass |
| `DatatypeFacts` (where the facts go: statements, contracts, quantifiers, axioms, loops, CFG, function bodies) | `.bpl` | SAFE | 15 pass (`--vcgen symexec`) |
| `RecNeverApplied` (structural and `decreases` measures, never applied) | `.bpl` | SAFE | 5/5 pass |
| `RecGround` (ground applications: literals, `2 + 3`, nested, in a constant, a quantifier, a function body) | `.bpl` | SAFE | 9 pass, `cst`, `quant`, `body` fail (Strata unfolds only the ground calls of procedure statements; the claims are true) |
| `RecRequires` (`requires`: no axiom for `half(0 - 2)`) | `.bpl` | UNSAFE (`set_r_calls_half_0`) | 5 pass, `set_r_calls_half_0` fail |
| `RecMutual` (`even`/`odd`) | `.bpl` | SAFE | 7/7 pass |
| `RecDatatype` (list-valued `app`, `rev`, `len` on constructor terms) | `.bpl` | SAFE | 6/6 pass |
| `CfgDeadInvariant` (string `loopInvariant` on a block the entry does not reach) | `.bpl` | SAFE | 1/1 pass (`--vcgen symexec`) |
| `PluginTypeParams`, `PluginCover`, `PluginPolyProc` (study s07), `PluginDatatypeParams`, `PluginPolyLemma` | `.bpl`; the plugin rejects it | | |
| `TopLevelBlock` (a top-level block command and a procedure) | `.bpl` | UNSAFE (`wrong`) | |
| `BvConversions` (`bv8.toInt`, `as_bv8`) | `.bpl` | times out (the quantified `as_bv8` axiom); `neg` alone and `wrap` alone are SAFE, and so are the regressions `bv_signed` and `bv_from_int` | |
| `PluginDatatypeExists` (was regression `dt_exists_fresh`), `PluginDatatypeExistsMentioned` (was `dt_exists`), `PluginDatatypeNotForall`, `PluginDatatypeExistsEnsures`, `PluginDatatypeExistsInvariant`, `PluginDatatypeQuantInFunction` | `.bpl`; the plugin rejects it (regression `unsupported_*`) | | |
| `PluginDatatypeAssumeVacuous` (was regression `dt_assume_vacuous`), `PluginDatatypeForallAxiom`, `PluginDatatypeForallRequires`, `PluginDatatypeNotExistsFreeRequires`, `PluginDatatypeForallBodylessEnsures` (universal force in an assumption) | `.bpl`; the plugin rejects it | | |
| `PluginRecSymbolic`, `PluginRecSymbolicFunction` (application to a variable, in a procedure and in a function body), `PluginRecNoParams` | `.bpl`; the plugin rejects it | | |
| `PluginRecFuel` (`fib(40)`: more than 1,000,000 evaluation steps), `PluginRecStuck` (evaluation stops at an uninterpreted function): `{:strata_rec_no_value}` | `.bpl`; the plugin rejects it | | |
| `PluginHeapApi` (`Field`, without `--heap-api on`) | `.bpl` of the elaborated heap; the plugin rejects it | | |
| `HeapWellFormed` (whole-heap `havoc`) | exit 1, Strata's heap well-formedness error | | |
| `RejectCfgStringInvariant` (string `loopInvariant` on a reachable block) | exit 1 | | |
| `PluginString`, `PluginSequence`, `PluginSet`, `PluginStrings` (literals with escapes, regular expressions) | `.bpl`; the plugin rejects it | | |
| `PluginLambda`, `PluginLambdas` (captured variables, a function as a value, a lambda under a quantifier) | `.bpl`; the plugin rejects it | | |
| `PluginAxiomAfterCheck` (axiom after a generated well-formedness lemma) | `.bpl`; the plugin rejects it | | |
| `PluginAxiomAfterProc`, `PluginDistinctAfterProc`, `PluginAxiomAfterLemma` (study s30a-s30c) | `.bpl`; the plugin rejects it | | |
| `RejectOldInParam`, `RejectOldOutParam`, `RejectOldLocal`, `RejectOldRequires` (study s35b-s35e) | exit 1 | | |
| `RejectLabelNested`, `RejectLabelCfg` (study s32b, s32c) | exit 1 | | |
| `RejectTypeError`, `RejectParseError` | exit 1 | | |
