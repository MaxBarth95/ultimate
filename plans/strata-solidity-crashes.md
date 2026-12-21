# Task D: two Ultimate crashes on Strata-Solidity programs

Branch `strata-solidity-crashes`, based on `188318020d` (head of `strata-lambdas`).

With the prelude pruned, 10 Solidity programs stop with an exception instead of a verdict
(`docs/strata-frontend/other-languages.md`, "Results: Solidity").

## (a) `No corresponding IProgramFunction for ($mapConst1 ...)` (5 programs)

Root cause, found on plain Boogie: `Boogie2SmtSymbolTable.declareFunction` defines a `{:const_array}`
function with `define-fun` over SMT's `const`, but unlike every other declared or `smtdefined` function it
does not register an `IProgramFunction`. Procedures never ask for it, but the axioms do:
`Boogie2SMT`'s constructor calls `TermVarsFuns.computeTermVarsFuns` on the conjunction of all axioms, which
looks up the program function of every non-theory function symbol and throws.

The Solidity programs reach it through 0-ary Core functions with a constant map in the body
(`ancestorsForAxiomIsolation`, `ancestorsPerType`), which the exporter writes as a constant and an axiom.
Neither the exporter nor the plugin is at fault: `axiom c == f(0)` with `f` a `{:const_array}` function
crashes on plain Boogie.

Fix (Ultimate, minimal): register a `ProgramFunction` for the defined function in the `{:const_array}`
branch, as the `smtdefined` branch does. The semantics are unchanged: the function is still the
`define-fun` with body `((as const (Array K V)) x)`, i.e. `forall k :: m[k] == x`.

## (b) `support for alternating quantifiers not yet implemented` (5 programs)

Statement: in every one of the 5 programs, a procedure `<f>$post<i>` that Strata-Solidity generates for the
postcondition of a ghost function assigns the postcondition to its Boolean output,
`$result := forall m, k, v :: sum(m[k := v]) == sum(m) - m[k] + v`. The exporter and the plugin pass it
through; no lambda is involved. The assignment's transition formula is `$result' = (forall ...)`. The
ICFG builder (`Statements2TransFormula.skolemize`, on by default: "simple partial skolemization") brings it
into NNF and prenex normal form. `=` of a Boolean and a `forall` becomes
`($result' and forall ...) or (not $result' and exists ...)`, and the prenex form is `exists forall` or
`forall exists` depending on the order of the equality's arguments. `forall` first is accepted (the formula
is kept); `exists` first with more than one block throws. A plain Boogie program
`$result := (forall x : int :: g(x) == 0);` crashes. The same exception is LIMITATIONS.md §5.3 / eval finding 3
(`assume forall ...; assume exists ...`).

Fix (Ultimate, in `skolemize`): when the prenex form starts with an `exists` block followed by more
blocks, replace the outermost `exists` block by fresh auxiliary variables, as for a single block, and keep
the remaining quantifier blocks in the formula. Sound because a TransFormula's auxiliary variables are
existentially quantified at the outermost level: `exists x. Q y. phi` equals `exists aux. (Q y. phi)[aux/x]`.
The case `forall` first already keeps all quantifiers, so quantified transition formulas are nothing new
downstream.

Fixing it in Ultimate rather than rejecting in the plugin: the encoding is straightforward and
equivalence-preserving, and it also fixes plain Boogie and the Strata corpus programs of finding 3.

## Tests

- Plain Boogie, `regression/bpl`: `toolDirectives/ConstArrayInAxiom{,Wrong}.bpl`,
  `QuantifiedAssignment0{1,2}.bpl` (safe and unsafe each).
- Strata Core, `regression/strata`: `sol_mapconst_axiom{,_wrong}.core.st`,
  `sol_quantified_result{,_wrong}.core.st`.
- Whole `regression/strata` folder before and after, on tool copies (base and patched); `regression/bpl`
  before and after because the change is in general Boogie handling.
- The 10 Solidity programs after the fix, compared with Strata-Solidity's verdicts
  (`eval/frontends-solidity.csv`); plus `EqualitySimplification.lean#21`, `#29`.

## Docs

New `docs/strata-frontend/solidity-crashes.md`; short notes in `LIMITATIONS.md` (§5.3, §6 item 9) and
`other-languages.md` (the "Errors" paragraph).
