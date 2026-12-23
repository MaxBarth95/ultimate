/-
  Strata Core (type-checked `Core.Program`) to Boogie, as Ultimate's Boogie
  parser reads it. Subset of steps 1 and 3; see docs/strata-frontend/PLAN.md.

  Every emitted statement and specification clause is on a line of its own, and
  each line carries the Strata range it came from, so that the driver can write
  the source map.
-/
import Strata.Languages.Core.Verifier
import StrataToBoogie.Names

namespace StrataToBoogie

open Lambda Imperative

/-- A range in the `.core.st` file: lines and columns are 1-based, the end
    column is exclusive. -/
structure Range where
  startLine : Nat
  startColumn : Nat
  endLine : Nat
  endColumn : Nat
deriving Inhabited, BEq, Repr

def Range.toJson (r : Range) : Lean.Json :=
  Lean.Json.mkObj [("startLine", Lean.toJson r.startLine),
                   ("startColumn", Lean.toJson r.startColumn),
                   ("endLine", Lean.toJson r.endLine),
                   ("endColumn", Lean.toJson r.endColumn)]

def Range.ofSourceRange (fm : Lean.FileMap) (sr : Strata.SourceRange) : Option Range :=
  if sr.isNone then none
  else
    let s := fm.toPosition sr.start
    let e := fm.toPosition sr.stop
    some { startLine := s.line, startColumn := s.column + 1,
           endLine := e.line, endColumn := e.column + 1 }

/-- One line of the Boogie output. -/
structure Line where
  text : String
  range : Option Range := none
  /-- The Strata label of the assertion or specification clause on this line. -/
  label : Option String := none
  /-- What the check on this line checks, as a noun phrase for result messages
      ("assertion keeps_value", "postcondition next"). -/
  check : Option String := none
  /-- Set for a statement that the exporter generates and that has no Strata counterpart:
      `inoutEntry` (`g := g$in`) or `measure` (`$dec1 := m`). Ultimate hides these steps in
      counterexamples. -/
  generated : Option String := none
  /-- Set for a formula that Strata uses as a value or condition, which later claims can depend
      on either way, although Boogie states it as an `assume` or `assert`: the conditions of a
      `cfg` branch and the decrease of a loop measure. The plugin's support checker reads it
      (`value` in the source map). -/
  value : Bool := false
deriving Inhabited

/-- A Boogie identifier of a procedure: the Strata name it stands for, its kind, and the line of
    its declaration. -/
structure NameInfo where
  name : String
  kind : String
  line : Option Nat := none
deriving Inhabited

def NameInfo.fields (n : NameInfo) : List (String × Lean.Json) :=
  [("name", Lean.toJson n.name), ("kind", Lean.toJson n.kind)] ++
    (match n.line with | some l => [("line", Lean.toJson l)] | none => [])

def NameInfo.toJson (n : NameInfo) : Lean.Json := Lean.Json.mkObj n.fields

/-- A Boogie procedure: the Strata procedure or lemma it comes from, and its variables. -/
structure ProcNames where
  bname : String
  info : NameInfo
  vars : Array (String × NameInfo)
deriving Inhabited

def ProcNames.toJson (p : ProcNames) : Lean.Json :=
  Lean.Json.mkObj (p.info.fields ++
    [("variables", Lean.Json.mkObj (p.vars.toList.map fun (b, n) => (b, n.toJson)))])

/-- What the exporter writes: the Boogie lines and the identifier table of the source map. -/
structure Output where
  lines : Array Line
  procs : Array ProcNames
  globals : Array (String × NameInfo)

inductive Err where
  /-- A construct outside the supported subset (exit code 4). -/
  | unsupported (msg : String) (range : Option Range)
  /-- A bug of the exporter or an unexpected program shape (exit code 3). -/
  | internal (msg : String)

abbrev Expr := Core.Expression.Expr

/-- A datatype fact (see `emitDatatypes`): a formula about a term, true for every value of
    Strata's datatypes, and the bound variables the term mentions. -/
structure Fact where
  text : String
  deps : List String

/-- A term as an operand of `==`: parenthesised unless it is an identifier or a number. -/
def operand (t : String) : String :=
  if t.all (fun c => c.isAlphanum || c == '$' || c == '_') then t else s!"({t})"

/-- A constructor of a datatype: Boogie names of the constructor, its tester and its
    selectors. -/
structure CtorInfo where
  bname : String
  tester : String
  sels : List String
  /-- The fields whose type is a datatype of the same block: their index, and the size
      function of their type. -/
  recFields : List (Nat × String) := []
  /-- The fields whose type is a datatype: their index, and the Strata name of their type. -/
  dtFields : List (Nat × String) := []
deriving Inhabited

/-- A datatype: its Strata name, Boogie names of the type, of its tag function and, if its block
    is recursive, of its size function, and its constructors. -/
structure DtInfo where
  name : String
  bname : String
  tag : String
  size : Option String
  /-- Whether the datatype has finitely many values (`Color`, or a record of `bool`s). -/
  hasFiniteValues : Bool := false
  ctors : List CtorInfo

/-- `C(s1(t), ..., sn(t))`, the constructor `c` applied to the fields of `t`. -/
def CtorInfo.rebuild (c : CtorInfo) (t : String) : String :=
  if c.sels.isEmpty then c.bname
  else s!"{c.bname}({", ".intercalate (c.sels.map (s!"{·}({t})"))})"

/-- The fact that `t` (printed without enclosing parentheses) is built by exactly one of the
    constructors, from its own fields. With one constructor `C`: `isC(t) && t == C(s(t))`. With
    more, the tag says which tester holds:
    `0 <= D$tag(t) && D$tag(t) < 2 && (isNil(t) <==> D$tag(t) == 0) && (isCons(t) <==> D$tag(t) == 1)
    && (isNil(t) ==> t == Nil) && (isCons(t) ==> t == Cons(head(t), tail(t)) && List$size(t) >
    List$size(tail(t))) && List$size(t) >= 0`. For an enum, `(t == Red || t == Green)`: the axioms
    of the constants say the rest. -/
def DtInfo.wf (d : DtInfo) (t : String) : String := Id.run do
  -- In a recursive block, the size of `t` is not negative and greater than that of each field of
  -- the block's types (`size` is the height).
  let sizeNonneg := match d.size with | some sz => [s!"{sz}({t}) >= 0"] | none => []
  -- A value built by a constructor with such a field has a size of at least 1: Strata's rank
  -- axioms say so, and a termination lemma can need it (`0 < rank(xs)`).
  let shape (c : CtorInfo) : String :=
    let smaller := c.recFields.map fun (k, fsz) =>
      s!"{d.size.getD ""}({t}) > {fsz}({c.sels.getD k ""}({t}))"
    let pos := if c.recFields.isEmpty then [] else [s!"{d.size.getD ""}({t}) >= 1"]
    " && ".intercalate (s!"{operand t} == {c.rebuild t}" :: smaller ++ pos)
  -- An enum: one of its constants, whose tag, testers and size the axioms give.
  if d.ctors.all (·.sels.isEmpty) then
    return "(" ++ " || ".intercalate (d.ctors.map fun c => s!"{operand t} == {c.bname}") ++ ")"
  match d.ctors with
  | [c] => " && ".intercalate ([s!"{c.tester}({t})", shape c] ++ sizeNonneg)
  | cs =>
    let tagT := s!"{d.tag}({t})"
    let iffs := cs.zipIdx.map fun (c, i) => s!"({c.tester}({t}) <==> {tagT} == {i})"
    let eqs := cs.map fun c => s!"({c.tester}({t}) ==> {shape c})"
    " && ".intercalate ([s!"0 <= {tagT}", s!"{tagT} < {cs.length}"] ++ iffs ++ eqs ++ sizeNonneg)

/-- The fact about `C(args)` for the `i`th constructor `C`: its tag is `i` (so that it satisfies
    `DtInfo.wf`, which matters for the witness of an `exists`), its tester holds, the others do
    not, and its selectors give `args`. -/
def DtInfo.con (d : DtInfo) (i : Nat) (args : List String) : String :=
  let c := d.ctors.getD i default
  let app := s!"{c.bname}({", ".intercalate args})"
  let tag := if d.ctors.length > 1 then [s!"{d.tag}({app}) == {i}"] else []
  let testers := d.ctors.zipIdx.map fun (c', j) =>
    if j == i then s!"{c'.tester}({app})" else s!"!{c'.tester}({app})"
  let sels := (c.sels.zip args).map fun (sel, a) => s!"{sel}({app}) == {operand a}"
  -- Acyclicity, for the terms the program mentions: `C(a)` is larger than its fields `a_k` of
  -- the block's types, so `l == Cons(1, l)` gives `size(l) > size(l)`.
  let sizes := match d.size with
    | some sz => s!"{sz}({app}) >= 0" :: c.recFields.map fun (k, fsz) =>
        s!"{sz}({app}) > {fsz}({args.getD k ""})"
    | none => []
  " && ".intercalate (tag ++ testers ++ sels ++ sizes)

/-- What a caller needs to know about a procedure. -/
structure ProcInfo where
  bname : String
  inputs : List String
  outputs : List String
  freeRequires : List Expr
  polymorphic : Bool

/-- What the exporter needs to know about `rec` functions besides the program: Strata's rank
    functions (`List..adtRank`), which `termCheck` declares, with their datatype; the preconditions
    of each `rec` function before precondition elimination, with its parameters; and the factory
    in which Strata's evaluator computes ground applications (or why there is none). -/
structure RecAux where
  rankFuncs : Std.HashMap String String := {}
  recPre : Std.HashMap String (List Core.CoreIdent × List Expr) := {}
  evalFactory : Except String (@Lambda.Factory Core.CoreLParams) := .error "no rec function"

structure St where
  fm : Lean.FileMap
  /-- Strata's function factory after monomorphization. -/
  factory : @Lambda.Factory Core.CoreLParams
  out : Array Line := #[]
  indent : Nat := 0
  procs : Std.HashMap String ProcInfo := {}
  /-- Innermost scope first: Strata name (or `old x`) to Boogie expression. -/
  scopes : List (List (String × String)) := []
  usedVars : Std.HashSet String := {}
  usedLabels : Std.HashSet String := {}
  /-- Hoisted local declarations of the current procedure. -/
  decls : Array Line := #[]
  /-- Enclosing labelled blocks: Strata label to Boogie exit label. -/
  exits : List (String × String) := []
  /-- Labels of the current CFG body: Strata label to Boogie label. -/
  cfgLabels : List (String × String) := []
  counter : Nat := 0
  /-- Declared abstract types (Strata names). -/
  types : Std.HashSet String := {}
  /-- Constants, i.e. nullary functions: Strata name to Boogie name. -/
  consts : Std.HashMap String String := {}
  /-- Functions with parameters: Strata name to Boogie name and arity. -/
  funcs : Std.HashMap String (String × Nat) := {}
  /-- Boogie names of the global constants. Parameters and locals avoid them. -/
  globalVars : Std.HashSet String := {}
  /-- Type synonyms: name to parameters and right-hand side. -/
  synonyms : Std.HashMap String (List String × LMonoTy) := {}
  /-- Helper declarations, in order of first use (see `requireHelper`). -/
  helpers : Array Line := #[]
  helperNames : Std.HashSet String := {}
  /-- `{:const_array}` functions, by printed map type. -/
  constArrays : Std.HashMap String String := {}
  /-- Strata names of the functions that have no Boogie body; they may appear in triggers. -/
  uninterp : Std.HashSet String := {}
  /-- Variables of the current procedure: Boogie name to Strata name. -/
  vars : Array (String × NameInfo) := #[]
  /-- The identifier table: procedures and lemmas, in order. -/
  procNames : Array ProcNames := #[]
  /-- The identifier table: constants and functions, in order. -/
  globalNames : Array (String × NameInfo) := #[]
  /-- The CFG block being emitted, if any. -/
  block : Option String := none
  /-- Datatype facts about the terms printed so far (see `withFacts`). -/
  facts : Array Fact := #[]
  /-- Datatypes by Strata name. -/
  datatypes : Std.HashMap String DtInfo := {}
  /-- Constructors by Strata name: their datatype and their index in it. -/
  ctors : Std.HashMap String (DtInfo × Nat) := {}
  /-- Functions with a Boogie body: Strata name to parameter names and body. Ultimate expands
      them, so the facts of a call are those of the body. -/
  bodies : Std.HashMap String (List String × Expr) := {}
  /-- What `exportProgram` gets from the driver about `rec` functions and rank functions. -/
  aux : RecAux := {}
  /-- The `rec` functions declared so far (Strata names). -/
  recs : Std.HashSet String := {}
  /-- The values of ground applications of `rec` functions, as axioms (see `groundFact`). -/
  recAxioms : Array Line := #[]
  /-- The ground applications evaluated so far, as printed. -/
  recFactKeys : Std.HashSet String := {}
  /-- Census mode (`--all-unsupported`, see `censusProgram`): `unsupported` records the construct
      here and goes on with a default value instead of failing. -/
  census : Bool := false
  /-- Set while a `rec` function's defining axiom is printed: its applications get no value
      facts there (`groundFact`), as before the definition was exported. -/
  inRecDef : Bool := false
  /-- The type variables bound where the exporter is: the type parameters of the declaration
      being written, and those of the enclosing quantifiers (`printExpr`). -/
  tyScope : List String := []
  /-- The number of top-level block commands written so far (`emitProc`). -/
  blocks : Nat := 0
  /-- The constants written for literals without Boogie syntax, by their declaration
      (`opaqueConst`). -/
  opaqueNames : Std.HashMap String String := {}
  /-- The types of the bound variables, as `bvs` in `printExpr` names them: the front of this list
      goes with `bvs`, also in a `printExpr` that starts with no bound variables. -/
  bvTys : List LMonoTy := []
  /-- The number of lambdas lifted so far (`printLambda`). -/
  lambdas : Nat := 0
  found : Array (String × Option Range) := #[]

abbrev M := StateT St (Except Err)

/-- Steps (calls of Strata's evaluator, on any subexpression) allowed for computing the value of
    one ground application of a `rec` function. -/
def evalBudget : Nat := 1000000

/-- Nesting depth allowed for that evaluation (the fuel of `LExpr.eval`). -/
def evalDepth : Nat := 20000

def unsupported [Inhabited α] (msg : String) (r : Option Range) : M α := do
  if (← get).census then
    modify fun st => { st with found := st.found.push (msg, r) }
    return default
  throw (.unsupported msg r)
def internal (msg : String) : M α := throw (.internal msg)

def mdRangeOf (fm : Lean.FileMap) (md : MetaData Core.Expression) : Option Range :=
  match getFileRange md with
  | some fr => Range.ofSourceRange fm fr.range
  | none => none

def mdRange (md : MetaData Core.Expression) : M (Option Range) := do
  return mdRangeOf (← get).fm md

/-- The range of an expression, or `dflt` when it has none. -/
def exprRange (e : Expr) (dflt : Option Range) : M (Option Range) := do
  let m := e.metadata
  if m.isSynthesized then return dflt
  match Range.ofSourceRange (← get).fm m.range with
  | some r => return some r
  | none => return dflt

def emit (text : String) (r : Option Range) (label : Option String := none)
    (check : Option String := none) (generated : Option String := none) (value := false) :
    M Unit :=
  modify fun s =>
    let l : Line := { text := "".pushn ' ' (2 * s.indent) ++ text, range := r, label, check,
                      generated, value }
    { s with out := s.out.push l }

/-- Record the Boogie variable `b` of the current procedure in the identifier table. -/
def recordVar (b name kind : String) (r : Option Range) : M Unit :=
  modify fun s => { s with vars := s.vars.push (b, { name, kind, line := r.map (·.startLine) }) }

/-- Record a global Boogie identifier (constant or function) in the identifier table. -/
def recordGlobal (b name kind : String) (r : Option Range) : M Unit :=
  modify fun s =>
    let n : NameInfo := { name, kind, line := r.map (·.startLine) }
    { s with globalNames := s.globalNames.push (b, n) }

/-- A label line, indented one level less than the statements around it. -/
def emitLabel (lbl : String) (r : Option Range) : M Unit :=
  modify fun s =>
    let l : Line := { text := "".pushn ' ' (2 * (s.indent - 1)) ++ lbl ++ ":", range := r }
    { s with out := s.out.push l }

def indented (k : M α) : M α := do
  modify fun s => { s with indent := s.indent + 1 }
  let a ← k
  modify fun s => { s with indent := s.indent - 1 }
  return a

def withScope (k : M α) : M α := do
  modify fun s => { s with scopes := [] :: s.scopes }
  let a ← k
  modify fun s => { s with scopes := s.scopes.drop 1 }
  return a

/-- Run `k` with `env` as the only scope (used to read a callee's contract). -/
def withEnv (env : List (String × String)) (k : M α) : M α := do
  let saved := (← get).scopes
  modify fun s => { s with scopes := [env] }
  let a ← k
  modify fun s => { s with scopes := saved }
  return a

def bind (x b : String) : M Unit :=
  modify fun s => match s.scopes with
    | sc :: rest => { s with scopes := ((x, b) :: sc) :: rest }
    | [] => { s with scopes := [[(x, b)]] }

def lookupVar (x : String) (r : Option Range) : M String := do
  for sc in (← get).scopes do
    if let some b := sc.lookup x then return b
  if x.startsWith Core.CoreIdent.oldStr then
    unsupported s!"`old` of `{(x.drop Core.CoreIdent.oldStr.length).toString}`, which is not an inout parameter" r
  unsupported s!"unknown variable `{x}`" r

def freshVar (base : String) : M String := do
  let s ← get
  if !s.usedVars.contains base then
    set { s with usedVars := s.usedVars.insert base }
    return base
  let mut k := 2
  while (← get).usedVars.contains s!"{base}$v{k}" do k := k + 1
  let name := s!"{base}$v{k}"
  modify fun s => { s with usedVars := s.usedVars.insert name }
  return name

/-- A fresh generated variable `base` followed by a number. -/
def freshGenVar (base : String) : M String := do
  let mut k := 1
  while (← get).usedVars.contains s!"{base}{k}" do k := k + 1
  let name := s!"{base}{k}"
  modify fun s => { s with usedVars := s.usedVars.insert name }
  return name

/-- Fresh labels: each of `bases` followed by the same number. -/
def freshLabels (bases : List String) : M (List String) := do
  let used := (← get).usedLabels
  let mut k := (← get).counter + 1
  while bases.any (fun b => used.contains s!"{b}{k}") do k := k + 1
  let names := bases.map (s!"{·}{k}")
  modify fun s => { s with counter := k,
                           usedLabels := names.foldl (·.insert ·) s.usedLabels }
  return names

/-- A fresh label `base` followed by a number. -/
def freshLabel (base : String) : M String := do
  return (← freshLabels [base]).headD base

/-! ## Helper declarations

Operators without Boogie syntax become functions declared once, at the top of the output, when
first used. Their names contain `$` followed by a lower-case letter, so they cannot clash with an
escaped Strata name. -/

/-- A declaration for something of Strata that Boogie has no counterpart for (step 12): an
    operator of Strata's factory, a type or a literal. It goes with the helpers, but carries the
    Strata range of its first use, which the plugin reports when it rejects it. -/
def requireOpaque (name decl : String) (r : Option Range) : M Unit :=
  modify fun st =>
    if st.helperNames.contains name then st
    else { st with helperNames := st.helperNames.insert name,
                   helpers := st.helpers.push { text := decl, range := r } }

/-- Declare the helper `name` with the declaration `decl`, unless it is declared already. -/
def requireHelper (name decl : String) : M Unit :=
  modify fun st =>
    if st.helperNames.contains name then st
    else { st with helperNames := st.helperNames.insert name,
                   helpers := st.helpers.push { text := decl } }

/-- `|x|` on `int`. -/
def absHelper : M String := do
  requireHelper "$abs" "function $abs($x: int): int { if $x >= 0 then $x else -$x }"
  return "$abs"

/-- Truncating division, as Strata's SMT encoding defines it:
    `ite(a * b >= 0, q, -q)` with `q = div(|a|, |b|)`. `a * b >= 0` is written without the
    product, which would be nonlinear. -/
def divTHelper : M String := do
  let abs ← absHelper
  requireHelper "$divT" (s!"function $divT($x: int, $y: int): int \{ " ++
    s!"if ($x >= 0 && $y >= 0) || ($x <= 0 && $y <= 0) then {abs}($x) / {abs}($y) " ++
    s!"else -({abs}($x) / {abs}($y)) }")
  return "$divT"

/-- Truncating remainder, as Strata's SMT encoding defines it: `a - b * divT(a, b)`, so
    `modT(a, 0) = a`. For `b != 0` this is `|a| mod |b|` with the sign of `a`, written without
    the product. -/
def modTHelper : M String := do
  let abs ← absHelper
  requireHelper "$modT" (s!"function $modT($x: int, $y: int): int \{ " ++
    s!"if $y == 0 then $x else if $x >= 0 then {abs}($x) % {abs}($y) " ++
    s!"else -({abs}($x) % {abs}($y)) }")
  return "$modT"

/-- A bit-vector operation of width `n` as a function with `{:builtin "op"}`. Ultimate ignores
    `{:bvbuiltin}` (study U2). `arity` is 1 or 2; `pred` says whether the result is `bool`. -/
def bvBuiltin (op : String) (n : Nat) (arity : Nat := 2) (pred := false) : M String := do
  let name := s!"${op}{n}"
  let params := if arity == 1 then s!"$x: bv{n}" else s!"$x: bv{n}, $y: bv{n}"
  let res := if pred then "bool" else s!"bv{n}"
  requireHelper name s!"function \{:builtin \"{op}\"} {name}({params}): {res};"
  return name

/-- `sign_extend` or `zero_extend` (`kind`) of a bit vector of width `n` by `n` bits. -/
def bvExtend (kind : String) (n : Nat) : M String := do
  let name := s!"${kind}{n}"
  requireHelper name
    s!"function \{:builtin \"{kind}\"} \{:indices {n}} {name}($x: bv{n}): bv{2 * n};"
  return name

def bvLit (v n : Nat) : String := s!"{v % 2 ^ n}bv{n}"

/-- Strata's overflow predicate `kind` on width `n`, defined by a Boogie body from builtin
    operations, as Strata's SMT encoding defines it (`bvsaddo`, ..., `bvumulo`). -/
def bvOverflowHelper (kind : Core.BvOpKind) (n : Nat) : M String := do
  let name := s!"$bv{kind}{n}"
  if (← get).helperNames.contains name then return name
  let zero := bvLit 0 n
  let minS := bvLit (2 ^ (n - 1)) n
  let ones := bvLit (2 ^ n - 1) n
  let binary := s!"($x: bv{n}, $y: bv{n}): bool"
  let decl ← match kind with
    | .SNegOverflow => pure s!"($x: bv{n}): bool \{ $x == {minS} }"
    | .UNegOverflow => pure s!"($x: bv{n}): bool \{ $x != {zero} }"
    | .SAddOverflow | .SSubOverflow =>
      let slt ← bvBuiltin "bvslt" n (pred := true)
      let op ← bvBuiltin (if kind == .SAddOverflow then "bvadd" else "bvsub") n
      let sameSign := if kind == .SAddOverflow then "==" else "!="
      pure (binary ++ s!" \{ ({slt}($x, {zero}) {sameSign} {slt}($y, {zero})) && " ++
        s!"({slt}({op}($x, $y), {zero}) != {slt}($x, {zero})) }")
    | .SMulOverflow =>
      let ext ← bvExtend "sign_extend" n
      let mul ← bvBuiltin "bvmul" (2 * n)
      let sle ← bvBuiltin "bvsle" (2 * n) (pred := true)
      let lo := bvLit (2 ^ (2 * n) - 2 ^ (n - 1)) (2 * n)
      let hi := bvLit (2 ^ (n - 1) - 1) (2 * n)
      let p := s!"{mul}({ext}($x), {ext}($y))"
      pure (binary ++ s!" \{ !({sle}({lo}, {p}) && {sle}({p}, {hi})) }")
    | .SDivOverflow => pure (binary ++ s!" \{ $x == {minS} && $y == {ones} }")
    | .UAddOverflow =>
      let ult ← bvBuiltin "bvult" n (pred := true)
      let add ← bvBuiltin "bvadd" n
      pure (binary ++ s!" \{ {ult}({add}($x, $y), $x) }")
    | .USubOverflow =>
      let ult ← bvBuiltin "bvult" n (pred := true)
      pure (binary ++ s!" \{ {ult}($x, $y) }")
    | .UMulOverflow =>
      let ext ← bvExtend "zero_extend" n
      let mul ← bvBuiltin "bvmul" (2 * n)
      let ugt ← bvBuiltin "bvugt" (2 * n) (pred := true)
      pure (binary ++ s!" \{ {ugt}({mul}({ext}($x), {ext}($y)), {bvLit (2 ^ n - 1) (2 * n)}) }")
    | _ => internal s!"no overflow predicate {kind}"
  requireHelper name s!"function {name}{decl}"
  return name

/-- `bvN.toUInt` (SMT `ubv_to_int`) as `{:builtin "bv2nat"}`, which Ultimate supports. -/
def bv2natHelper (n : Nat) : M String := do
  let name := s!"$bv2nat{n}"
  requireHelper name s!"function \{:builtin \"bv2nat\"} {name}($x: bv{n}): int;"
  return name

/-- `bvN.toInt`, the signed value, from the unsigned one. -/
def sbv2intHelper (n : Nat) : M String := do
  let u ← bv2natHelper n
  let name := s!"$sbv2int{n}"
  requireHelper name (s!"function {name}($x: bv{n}): int " ++
    s!"\{ if $x[{n}:{n - 1}] == 1bv1 then {u}($x) - {2 ^ n} else {u}($x) }")
  return name

/-- `as_bvN`, the bit vector of an `int` modulo `2^N` (SMT-LIB `int2bv`): the function and the
    axiom that says which bit vector it is. `$bv2natN` is injective, so this defines it. -/
def int2bvHelper (n : Nat) : M String := do
  let u ← bv2natHelper n
  let name := s!"$int2bv{n}"
  requireHelper name s!"function {name}($x: int): bv{n};"
  requireHelper s!"{name}$def"
    s!"axiom (forall $x: int :: \{ {name}($x) } {u}({name}($x)) == $x % {2 ^ n});"
  return name

/-! ## Types and expressions -/

partial def substTy (s : List (String × LMonoTy)) (t : LMonoTy) : LMonoTy :=
  match t with
  | .ftvar a => (s.lookup a).getD t
  | .tcons n args => .tcons n (args.map (substTy s))
  | .bitvec n => .bitvec n

/-- The type variables of `t`, in order, with repetitions. -/
partial def ftvarsOf (t : LMonoTy) : List String :=
  match t with
  | .ftvar a => [a]
  | .tcons _ args => args.flatMap ftvarsOf
  | .bitvec _ => []

/-- `<a, b>` for the type parameters `[a, b]`, nothing for none. -/
def typeArgsString (tvs : List String) : String :=
  if tvs.isEmpty then "" else s!"<{", ".intercalate (tvs.map escapeIdent)}>"

def bvWidths : List (String × Nat) :=
  [("W1", 1), ("W8", 8), ("W16", 16), ("W32", 32), ("W64", 64), ("W128", 128)]

/-- `s` as a Boogie attribute string, with the escapes of Ultimate's lexer (`\"`, `\n`, `\t`, `\r`;
    a backslash stays a backslash). -/
def attrStringEsc (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c => match c with
    | '"' => "\\\"" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r" | c => c.toString) ++ "\""

partial def printTy (t : LMonoTy) (r : Option Range) : M String := do
  match t with
  | .tcons "int" [] => return "int"
  | .tcons "bool" [] => return "bool"
  | .tcons "real" [] => return "real"
  | .bitvec n => if n == 0 then unsupported "type `bv0`" r else return s!"bv{n}"
  | .tcons "bv" [.tcons w []] =>
    match bvWidths.lookup w with
    | some n => return s!"bv{n}"
    | none =>
      -- `bv` applied to something that is not a width (`bv bool`): a type of Strata's own,
      -- written as below.
      requireOpaque "type bv" s!"type \{:strata_type \"bv\"} bv $a0;" r
      let aS ← printTy (.tcons w []) r
      return s!"bv {aS}"
  | .tcons "Map" [k, v] => return s!"[{← printTy k r}]{← printTy v r}"
  | .tcons n args =>
    if let some (ps, rhs) := (← get).synonyms[n]? then
      if ps.length == args.length then return ← printTy (substTy (ps.zip args) rhs) r
    if (← get).types.contains n then
      -- `T a (U int)`: Boogie applies a type constructor to its arguments without parentheses,
      -- and needs them around an argument that is itself an application or a map type.
      let mut s := escapeIdent n
      for a in args do
        let aS ← printTy a r
        s := s ++ " " ++ (if aS.any (· == ' ') || aS.startsWith "[" then s!"({aS})" else aS)
      return s
    match n with
    | "Heap" | "Ref" | "Field" | "FieldId" | "Locs" | "Tag" =>
      unsupported s!"type `{Std.format t}` (the heap API is not supported)" r
    | _ =>
      -- A type of Strata's own that Boogie has no counterpart for (`string`, `regex`,
      -- `Sequence a`, `Set a`, ...): an uninterpreted type with the marker `{:strata_type "n"}`,
      -- which says which one it stands for (step 12). The plugin rejects it.
      let ps := String.join ((List.range args.length).map (s!" $a{·}"))
      requireOpaque s!"type {n}"
        s!"type \{:strata_type {attrStringEsc n}} {escapeIdent n}{ps};" r
      modify fun st => { st with types := st.types.insert n }
      printTy t r
  -- A type variable: a type parameter of the declaration, or bound by a quantifier. Ultimate does
  -- not support them (`StrataSupportChecker`); Boogie does.
  | .ftvar a => return escapeIdent a

def unOps : List (String × String) := [("Int.Neg", "-"), ("Real.Neg", "-"), ("Bool.Not", "!")]

def binOps : List (String × String) :=
  [("Int.Add", "+"), ("Int.Sub", "-"), ("Int.Mul", "*"), ("Int.Div", "/"),
   ("Int.SafeDiv", "/"), ("Int.Mod", "%"), ("Int.SafeMod", "%"), ("Int.Lt", "<"),
   ("Int.Le", "<="), ("Int.Gt", ">"), ("Int.Ge", ">="),
   ("Real.Add", "+"), ("Real.Sub", "-"), ("Real.Mul", "*"), ("Real.Div", "/"),
   ("Real.Lt", "<"), ("Real.Le", "<="), ("Real.Gt", ">"), ("Real.Ge", ">="),
   ("Bool.And", "&&"), ("Bool.Or", "||"), ("Bool.Implies", "==>"), ("Bool.Equiv", "<==>")]

/-- The SMT-LIB operation of a bit-vector operator: the name, its arity, and whether its result is
    `bool`. A safe operator is its unsafe one; precondition elimination has added its checks. -/
def bvSmtOp : Core.BvOpKind → Option (String × Nat × Bool)
  | .Neg | .SafeNeg | .SafeUNeg => some ("bvneg", 1, false)
  | .Not => some ("bvnot", 1, false)
  | .Add | .SafeAdd | .SafeUAdd => some ("bvadd", 2, false)
  | .Sub | .SafeSub | .SafeUSub => some ("bvsub", 2, false)
  | .Mul | .SafeMul | .SafeUMul => some ("bvmul", 2, false)
  | .UDiv => some ("bvudiv", 2, false)
  | .UMod => some ("bvurem", 2, false)
  | .SDiv | .SafeSDiv => some ("bvsdiv", 2, false)
  -- Strata's `sMod` is SMT-LIB's `bvsrem`, not `bvsmod` (study E4).
  | .SMod | .SafeSMod => some ("bvsrem", 2, false)
  | .And => some ("bvand", 2, false)
  | .Or => some ("bvor", 2, false)
  | .Xor => some ("bvxor", 2, false)
  | .Shl => some ("bvshl", 2, false)
  | .UShr => some ("bvlshr", 2, false)
  | .SShr => some ("bvashr", 2, false)
  | .ULt => some ("bvult", 2, true)
  | .ULe => some ("bvule", 2, true)
  | .UGt => some ("bvugt", 2, true)
  | .UGe => some ("bvuge", 2, true)
  | .SLt => some ("bvslt", 2, true)
  | .SLe => some ("bvsle", 2, true)
  | .SGt => some ("bvsgt", 2, true)
  | .SGe => some ("bvsge", 2, true)
  | _ => none

partial def spine (e : Expr) (acc : List Expr) : Expr × List Expr :=
  match e with
  | .app _ f a => spine f (a :: acc)
  | _ => (e, acc)

/-- Drop one pair of parentheses enclosing the whole string. -/
def stripParens (s : String) : String := Id.run do
  let cs := s.toList
  if cs.head? != some '(' || cs.getLast? != some ')' then return s
  -- Boogie needs the parentheses around a quantifier.
  if s.startsWith "(forall " || s.startsWith "(exists " then return s
  let mut depth : Int := 0
  let mut i := 0
  for c in cs do
    if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 && i + 1 < cs.length then return s
    i := i + 1
  return String.ofList (cs.drop 1 |>.dropLast)

/-- A Boogie `real` literal: a decimal when the value has one, else a quotient. -/
def realLit (q : Rat) : String :=
  let neg := q.num < 0
  let n := q.num.natAbs
  let d := q.den
  -- d = 2^a * 5^b has a finite decimal expansion with max(a, b) digits.
  let rec strip (d p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => d
    | f + 1 => if d % p == 0 && d > 1 then strip (d / p) p f else d
  let s := if d == 1 then s!"{n}.0"
    else if strip (strip d 2 d) 5 d == 1 then
      let k := (List.range (d + 1)).find? (fun k => (10 ^ k) % d == 0) |>.getD 0
      let scaled := n * (10 ^ k / d)
      let ip := scaled / 10 ^ k
      let fp := toString (scaled % 10 ^ k)
      s!"{ip}." ++ "".pushn '0' (k - fp.length) ++ fp
    else s!"({n}.0 / {d}.0)"
  if neg then s!"(-{s})" else s

/-- Whether `e` mentions the bound variable `k` levels out. -/
partial def mentionsBVar (e : Expr) (k : Nat) : Bool :=
  match e with
  | .bvar _ i => i == k
  | .app _ f a => mentionsBVar f k || mentionsBVar a k
  | .ite _ c t f => mentionsBVar c k || mentionsBVar t k || mentionsBVar f k
  | .eq _ a b => mentionsBVar a k || mentionsBVar b k
  | .abs _ _ _ b => mentionsBVar b (k + 1)
  | .quant _ _ _ _ tr b => mentionsBVar tr (k + 1) || mentionsBVar b (k + 1)
  | _ => false

/-- The trigger groups of a quantifier (`LExpr.noTrigger`, or a `Triggers.addGroup` spine), each
    a list of terms. -/
partial def triggerGroups (tr : Expr) : Option (List (List Expr)) :=
  let rec group (g : Expr) (acc : List Expr) : Option (List Expr) :=
    match g with
    | .op _ o _ => if o.name == "TriggerGroup.empty" then some acc else none
    | .app _ (.app _ (.op _ o _) t) rest =>
      if o.name == "TriggerGroup.addTrigger" then group rest (t :: acc) else none
    | _ => none
  let rec groups (t : Expr) (acc : List (List Expr)) : Option (List (List Expr)) :=
    match t with
    | .bvar _ _ => some acc
    | .op _ o _ => if o.name == "Triggers.empty" then some acc else none
    | .app _ (.app _ (.op _ o _) g) rest =>
      if o.name == "Triggers.addGroup" then do
        let ts ← group g []
        groups rest (ts :: acc)
      else none
    | _ => none
  match tr with
  | .bvar _ _ => some []
  | _ => match groups tr [] with
    | some gs => some gs
    | none => some [[tr]]

/-! ## Datatype facts

Datatypes are uninterpreted in Boogie. Quantified axioms that define them (injectivity of the
constructors, exhaustiveness) have no finite model, so z3 cannot answer a satisfiable query
with them: it runs into the solver timeout or out of memory (PLAN.md, step 6). The exporter
therefore states the definition of the datatypes only for the terms that the program mentions:
while it prints an expression, it collects a `Fact` about each datatype term (`DtInfo.wf`) and
about each constructor application (`DtInfo.con`). Each fact holds for every value of Strata's
datatypes, so assuming it never proves a false claim. The facts of a statement are assumed
before it, those of a contract clause `P` are `free` clauses and guard the clause (`F ==> P`),
and those of a term under a quantifier guard the quantifier's body. -/

/-- The bound variables of `bvs` (innermost first) that `e` mentions. -/
def depsOf (bvs : List String) (e : Expr) : List String :=
  (List.range bvs.length).filterMap fun k => if mentionsBVar e k then bvs[k]? else none

def addFact (text : String) (deps : List String) : M Unit :=
  modify fun st => { st with facts := st.facts.push { text, deps } }

/-- The datatype `ty`, if it is one. -/
def dtOf (ty : Option LMonoTy) : M (Option DtInfo) := do
  match ty with
  | some (.tcons n []) => return (← get).datatypes[n]?
  | _ => return none

/-- The result type of an operator of type `ty` applied to `n` arguments. -/
def resultTy : Option LMonoTy → Nat → Option LMonoTy
  | some t, 0 => some t
  | some (.tcons "arrow" [_, b]), n + 1 => resultTy (some b) n
  | _, _ => none

/-- The fact `DtInfo.wf` about `t`, and the same about its fields of a finite datatype
    (`Box..c(b)` for `datatype Box { MkBox(c : Color) }`), and so on: a claim may need that such a
    field is one of the values of its type (`b == MkBox(Red()) || b == MkBox(Green())`) without
    mentioning the field. A claim about a field with infinitely many values (`int`, a list) has
    to mention the field, or a constructor application with it, to say anything about it, and
    those terms have their own facts; following such fields as well made the facts of a record
    with many fields slow for Ultimate's interpolation. `path` holds the types on the way. -/
partial def addWf (d : DtInfo) (t : String) (deps : List String) (path : List String := []) :
    M Unit := do
  addFact (d.wf t) deps
  let path := d.name :: path
  for c in d.ctors do
    for (k, n) in c.dtFields do
      if path.contains n then continue
      if let some fd := (← get).datatypes[n]? then
        if !fd.hasFiniteValues then continue
        addWf fd s!"{c.sels.getD k ""}({t})" deps path

/-- Run `k` and return the facts collected meanwhile; the facts collected before are kept. -/
def withFacts (k : M α) : M (α × Array Fact) := do
  let saved := (← get).facts
  modify fun st => { st with facts := #[] }
  let a ← k
  let fs := (← get).facts
  modify fun st => { st with facts := saved }
  return (a, fs)

/-- The conjunction of the facts, each once, or `none` if there are none. -/
def factConj (fs : Array Fact) : Option String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut parts : Array String := #[]
  for f in fs do
    if !seen.contains f.text then
      seen := seen.insert f.text
      parts := parts.push f.text
  if parts.isEmpty then none else some (" && ".intercalate parts.toList)

/-- `assume` the facts before a statement. Ultimate leaves the line out of counterexamples. -/
def emitFacts (fs : Array Fact) (r : Option Range) : M Unit := do
  if let some f := factConj fs then emit s!"assume {f};" r (generated := some "datatypeFacts")


/-- Whether `e` has no variables (of the program or bound) and no binders: a candidate for
    evaluation. -/
partial def isClosed (e : Expr) : Bool :=
  match e with
  | .read .. | .bvar .. | .quant .. | .abs .. => false
  | .app _ f a => isClosed f && isClosed a
  | .ite _ c t f => isClosed c && isClosed t && isClosed f
  | .eq _ a b => isClosed a && isClosed b
  | _ => true

/-- A Boogie string literal for an attribute: `"` and line breaks are replaced. -/
def attrString (s : String) : String :=
  "\"" ++ (s.map fun c => if c == '"' then '\'' else if c == '\n' then ' ' else c) ++ "\""

/-- A literal without Boogie syntax: the constant `$lit1`, ..., declared with `marker`, one per
    distinct literal. -/
def opaqueConst (marker : String) (ty : LMonoTy) (r : Option Range) : M String := do
  let tyS ← printTy ty r
  let key := s!"literal {marker}: {tyS}"
  match (← get).opaqueNames[key]? with
  | some b => return b
  | none =>
    let b := s!"$lit{(← get).opaqueNames.size + 1}"
    modify fun st => { st with opaqueNames := st.opaqueNames.insert key b }
    requireOpaque key s!"const {marker} {b}: {tyS};" r
    return b

/-- An operator of Strata's factory that Boogie has no counterpart for (step 12): the
    uninterpreted function `$strata$name`, with the factory's signature and type parameters and
    the marker `{:strata_op "name"}`, which says which operator it stands for. The plugin rejects
    it. `none` if `name` is not in the factory. -/
def opaqueOp (name : String) (r : Option Range) : M (Option (String × Nat)) := do
  let some f := (← get).factory[name]? | return none
  let b := s!"$strata${escapeIdent name}"
  let saved := (← get).tyScope
  modify fun st => { st with tyScope := f.typeArgs }
  let ps ← f.inputs.toList.zipIdx.mapM fun ((_, ty), k) => do return s!"$x{k}: {← printTy ty r}"
  let out ← printTy f.output r
  modify fun st => { st with tyScope := saved }
  requireOpaque s!"op {name}" (s!"function \{:strata_op {attrStringEsc name}} {b}" ++
    s!"{typeArgsString f.typeArgs}({", ".intercalate ps}): {out};") r
  modify fun st => { st with uninterp := st.uninterp.insert name }
  return some (b, f.inputs.length)

/-- `$apply`, the application of a function-typed value (marked type `arrow a b`) to an
    argument (step 13): an uninterpreted function marked `{:strata_apply}`. -/
def applyFn (r : Option Range) : M String := do
  let arrowS ← printTy (.tcons "arrow" [.ftvar "a", .ftvar "b"]) r
  requireOpaque "apply"
    s!"function \{:strata_apply} $apply<a, b>($f: {arrowS}, $x: a): b;" r
  return "$apply"

/-- The type of `e`, from the annotations Strata's type checker leaves; `tys` are the types of
    the bound variables. -/
partial def typeOfE (tys : List LMonoTy) (e : Expr) : Option LMonoTy :=
  match e with
  | .const _ c => some c.ty
  | .op _ _ ty => ty
  | .bvar _ i => tys[i]?
  | .read _ _ ty => ty
  | .abs _ _ ty b => do
    let t ← ty
    return .tcons "arrow" [t, ← typeOfE (t :: tys) b]
  | .quant .. | .eq .. => some (.tcons "bool" [])
  | .app _ f _ => match typeOfE tys f with
    | some (.tcons "arrow" [_, res]) => some res
    | _ => none
  | .ite _ _ a _ => typeOfE tys a

/-- The program variables `e` reads, with their types. -/
partial def readsOf (e : Expr) : List (String × LMonoTy) :=
  match e with
  | .read _ x (some ty) => [(x.name, ty)]
  | .abs _ _ _ b => readsOf b
  | .quant _ _ _ _ tr b => readsOf tr ++ readsOf b
  | .app _ f a => readsOf f ++ readsOf a
  | .ite _ c a b => readsOf c ++ readsOf a ++ readsOf b
  | .eq _ a b => readsOf a ++ readsOf b
  | _ => []

/-- `e` with its bound variables at or above `c` shifted by `n` (Strata's `liftBVars`). -/
partial def liftE (n : Nat) (e : Expr) (c : Nat := 0) : Expr :=
  match e with
  | .bvar m i => if i >= c then .bvar m (i + n) else e
  | .abs m x ty b => .abs m x ty (liftE n b (c + 1))
  | .quant m k x ty tr b => .quant m k x ty (liftE n tr (c + 1)) (liftE n b (c + 1))
  | .app m f a => .app m (liftE n f c) (liftE n a c)
  | .ite m x a b => .ite m (liftE n x c) (liftE n a c) (liftE n b c)
  | .eq m a b => .eq m (liftE n a c) (liftE n b c)
  | _ => e

/-- The number of arguments the operator `name` takes: a function of the program, or of
    Strata's factory. -/
def arityOf (name : String) : M (Option Nat) := do
  let st ← get
  if let some (_, n) := st.funcs[name]? then return some n
  if st.consts.contains name then return some 0
  return (st.factory[name]?).map (·.inputs.length)

/-- The parameter types of the arrow type `t`, `n` of them, and its result. -/
def arrowArgs : Nat → LMonoTy → Option (List LMonoTy)
  | 0, _ => some []
  | n + 1, .tcons "arrow" [a, b] => (arrowArgs n b).map (a :: ·)
  | _, _ => none

/-- The eta-expansion of the operator `f` (`o`, of type `oty`) applied to fewer arguments `args`
    than it takes: `fun y1 => ... fun yk => f(args, y1, ..., yk)`, which `printLambda` lifts. -/
def etaExpand (f : Expr) (o : Core.CoreIdent) (oty : Option LMonoTy) (args : List Expr) :
    M (Option Expr) := do
  let some n ← arityOf o.name | return none
  if args.length >= n then return none
  let some ty := oty | return none
  let rest := n - args.length
  let some allTys := arrowArgs n ty | return none
  let restTys := allTys.drop args.length
  let m := f.metadata
  let lifted := args.map (liftE rest ·)
  let vars := (List.range rest).reverse.map fun i => (LExpr.bvar m i : Expr)
  let body := (lifted ++ vars).foldl (fun acc a => LExpr.app m acc a) f
  return some (restTys.foldr (fun t b => LExpr.abs m "" (some t) b) body)

mutual
/-- Print an expression. Compound expressions are parenthesised. `bvs` names
    the bound variables, innermost first. `ctx` is the range of the enclosing
    construct, used when the expression has none of its own. -/
partial def printExpr (bvs : List String) (e : Expr) (ctx : Option Range) : M String := do
  let r ← exprRange e ctx
  match e with
  | .const _ c =>
    match c with
    | .intConst i => return if i < 0 then s!"(-{i.natAbs})" else s!"{i}"
    | .boolConst b => return if b then "true" else "false"
    | .rationalConst q => return realLit q
    | .bitvecConst n b => return bvLit b.toNat n
    -- A literal that Boogie has no syntax for (step 12): a constant with a marker that says
    -- which literal it is. A string's marker lists its elements (`{:strata_string "smt", 97, 98}`
    -- for "ab"), exactly; any other literal's marker holds Strata's text for it. The plugin
    -- rejects them.
    | .strConst car s =>
      let carrier := match car with
        | .bytes => "bytes" | .units => "units" | .units32 => "units32"
        | .codePoints => "codePoints" | .smt => "smt"
      let elems := String.join (s.val.map (s!", {·}"))
      opaqueConst s!"\{:strata_string {attrStringEsc carrier}{elems}}" c.ty r
    | _ => opaqueConst s!"\{:strata_literal {attrStringEsc (toString c)}}" c.ty r
  | .bvar _ i =>
    match bvs[i]? with
    | some n => return n
    | none => internal s!"unbound de Bruijn index {i}"
  | .read _ x ty =>
    let s ← lookupVar x.name r
    if let some d ← dtOf ty then addWf d (stripParens s) []
    return s
  | .eq _ a b => return s!"({← printExpr bvs a r} == {← printExpr bvs b r})"
  | .ite _ c t f =>
    return s!"(if {← printExpr bvs c r} then {← printExpr bvs t r} else {← printExpr bvs f r})"
  | .quant _ k name ty tr body =>
    let some ty := ty | unsupported "quantifier without a type annotation" r
    let tyS ← printTy ty r
    -- Type variables that no enclosing declaration or quantifier binds: this quantifier binds
    -- them, in Boogie's syntax `(forall<a> x: a :: ...)`.
    let scope := (← get).tyScope
    let newTvs := (ftvarsOf ty).eraseDups.filter (!scope.contains ·)
    let tvS := if newTvs.isEmpty then "" else s!"<{", ".intercalate (newTvs.map escapeIdent)}>"
    modify fun st => { st with tyScope := newTvs ++ st.tyScope }
    let base := if name.isEmpty then "" else escapeIdent name
    let n := s!"{base}$q{bvs.length}"
    let kw := match k with | .all => "forall" | .exist => "exists"
    let savedTys := (← get).bvTys
    modify fun st => { st with bvTys := ty :: st.bvTys }
    let trs ← printTriggers (n :: bvs) tr r
    -- The facts about terms that mention `n` guard the body.
    let mark := (← get).facts.size
    if let some d ← dtOf (some ty) then addWf d n [n]
    let bodyS ← printExpr (n :: bvs) body r
    modify fun st => { st with bvTys := savedTys }
    let st ← get
    let added : Array Fact := st.facts.extract mark st.facts.size
    let mine := added.filter fun (f : Fact) => f.deps.contains n
    let rest := added.filter fun (f : Fact) => !f.deps.contains n
    set { st with facts := st.facts.extract 0 mark ++ rest }
    let bodyS : String := match factConj mine, k with
      | none, _ => bodyS
      | some g, .all => s!"({g} ==> {bodyS})"
      | some g, .exist => s!"({g} && {bodyS})"
    modify fun st => { st with tyScope := scope }
    return s!"({kw}{tvS} {n}: {tyS} :: {trs}{bodyS})"
  | .abs _ name ty body =>
    let some ty := ty | unsupported "lambda without a type annotation" r
    printLambda bvs name ty body r
  | .op _ o oty =>
    -- A function used as a value (`add1` as an argument): its eta-expansion, a lambda.
    if let some lam ← etaExpand e o oty [] then return ← printExpr bvs lam r
    let s ← printApp bvs o.name oty [] r
    noteTerm bvs e o.name (resultTy oty 0) s
    return s
  | .app .. =>
    let (f, args) := spine e []
    match f with
    | .op _ o oty =>
      -- A partial application: its eta-expansion, a lambda.
      if let some lam ← etaExpand f o oty args then return ← printExpr bvs lam r
      -- More arguments than the operator takes (a selector whose field is a function, applied):
      -- the operator's result applied to the rest with `$apply`.
      if let some n ← arityOf o.name then
        if args.length > n then
          let m := f.metadata
          let mut s ← printExpr bvs ((args.take n).foldl (fun acc a => LExpr.app m acc a) f) r
          let ap ← applyFn r
          for a in args.drop n do
            s := s!"{ap}({stripParens s}, {stripParens (← printExpr bvs a r)})"
          return s
      let s ← printApp bvs o.name oty args r
      noteTerm bvs e o.name (resultTy oty args.length) s
      return s
    | _ =>
      -- A function-typed value applied to arguments: `$apply(f, x)`, once per argument.
      let mut s ← printExpr bvs f r
      let ap ← applyFn r
      for a in args do
        s := s!"{ap}({stripParens s}, {stripParens (← printExpr bvs a r)})"
      return s

/-- A lambda `fun x : T => body` (step 13), lifted: the function `$lambdaK`, whose parameters are
    the bound variables around the lambda and the program variables its body reads, returns a
    value of the marked type `arrow T R`, and a marked axiom defines it:

    ```
    function {:strata_lambda} $lambda1($c0: int, $v0: int): arrow int int;
    axiom {:strata_lambda_def "$lambda1"} (forall $c0: int, $v0: int, $x: int ::
      $apply($lambda1($c0, $v0), $x) == $x + $c0 + $v0);
    ```

    The lambda itself becomes `$lambda1(n$q0, y)`. Ultimate does not support it
    (`StrataSupportChecker`). -/
partial def printLambda (bvs : List String) (name : String) (ty : LMonoTy) (body : Expr)
    (r : Option Range) : M String := do
  let st ← get
  let outerTys := st.bvTys.take bvs.length
  let some rty := typeOfE (ty :: outerTys) body
    | unsupported "lambda whose result type is not known" r
  let k := st.lambdas + 1
  modify fun st => { st with lambdas := k }
  let b := s!"$lambda{k}"
  -- The parameters: the bound variables around the lambda, then the program variables it reads.
  let caps := (List.range bvs.length).map fun j => (s!"$c{j}", outerTys.getD j (.tcons "bool" []))
  let reads := (readsOf body).eraseDups
  let mut readArgs : Array String := #[]
  let mut readParams : Array (String × String × LMonoTy) := #[]
  for (x, xty) in reads do
    readArgs := readArgs.push (← lookupVar x r)
    readParams := readParams.push (x, s!"$v{readParams.size}", xty)
  let params := caps ++ readParams.toList.map fun (_, p, t) => (p, t)
  let arrowTy : LMonoTy := .tcons "arrow" [ty, rty]
  let tvs := ((params.map (·.2) ++ [arrowTy]).flatMap ftvarsOf).eraseDups.filter
    (!st.tyScope.contains ·)
  let saved := st.tyScope
  modify fun st => { st with tyScope := tvs ++ st.tyScope }
  let paramsS ← params.mapM fun (p, t) => do return s!"{p}: {← printTy t r}"
  let xS := s!"$x{if name.isEmpty then "" else "$" ++ escapeIdent name}"
  let tyS ← printTy ty r
  let arrowS ← printTy arrowTy r
  let ap ← applyFn r
  -- The body, with the lambda's variable as `$x`, the bound variables around it as `$c0`, ...,
  -- and the program variables as `$v0`, ... .
  let savedTys := (← get).bvTys
  modify fun st => { st with bvTys := ty :: outerTys }
  let (bodyS, _) ← withFacts (withEnv (readParams.toList.map fun (x, p, _) => (x, p))
    (printExpr (xS :: caps.map (·.1)) body r))
  modify fun st => { st with bvTys := savedTys, tyScope := saved }
  let app := s!"{b}({", ".intercalate (params.map (·.1))})"
  requireOpaque s!"lambda {b}" (s!"function \{:strata_lambda} {b}{typeArgsString tvs}" ++
    s!"({", ".intercalate paramsS}): {arrowS};") r
  requireOpaque s!"lambda def {b}" (s!"axiom \{:strata_lambda_def {attrStringEsc b}} " ++
    s!"(forall{typeArgsString tvs} {", ".intercalate (paramsS ++ [s!"{xS}: {tyS}"])} :: " ++
    s!"{ap}({app}, {xS}) == ({stripParens bodyS}));") r
  return s!"{b}({", ".intercalate (bvs ++ readArgs.toList)})"

/-- The fact `DtInfo.wf` about the term `e`, printed as `s`, if it is of a datatype and not
    built by a constructor (whose fact `DtInfo.con` says more). -/
partial def noteTerm (bvs : List String) (e : Expr) (name : String) (ty : Option LMonoTy)
    (s : String) : M Unit := do
  if (← get).ctors.contains name then return
  if let some d ← dtOf ty then addWf d (stripParens s) (depsOf bvs e)

/-- An operator or function `name` of type `oty` applied to `args`. -/
partial def printApp (bvs : List String) (name : String) (oty : Option LMonoTy)
    (args : List Expr) (r : Option Range) : M String := do
  let st ← get
  if args.isEmpty then
    if let some b := st.consts[name]? then return b
  if let some (b, arity) := st.funcs[name]? then
    if args.length != arity then unsupported s!"partial application of function `{name}`" r
    let as ← args.mapM fun a => do return stripParens (← printExpr bvs a r)
    let deps := (args.flatMap (depsOf bvs)).eraseDups
    if st.recs.contains name && !st.inRecDef then groundFact name b oty args as r
    if let some (d, i) := st.ctors[name]? then addFact (d.con i as) deps
    -- Ultimate expands a function with a body, so its facts are those of the body.
    if let some (ps, body) := st.bodies[name]? then
      let env := ps.zip (as.map fun a =>
        if a.all (fun c => c.isAlphanum || c == '$' || c == '_') then a else s!"({a})")
      let (_, fs) ← withFacts (withEnv env (printExpr [] body r))
      for f in fs do addFact f.text (f.deps ++ deps).eraseDups
    return s!"{b}({", ".intercalate as})"
  -- `!(a == b)` reads better as `a != b`.
  if let ("Bool.Not", [.eq _ a b]) := (name, args) then
    return s!"({← printExpr bvs a r} != {← printExpr bvs b r})"
  -- A monomorphized copy of a built-in operator (`select` at `int`, say) is that operator.
  let name := ((st.factory[name]?).bind (Strata.DL.Util.FuncAttr.findMonoCopyOf ·.attr)).getD name
  let as ← args.mapM (printExpr bvs · r)
  let call (f : String) : String := s!"{f}({", ".intercalate (as.map stripParens)})"
  match as with
  | [a] => if let some op := unOps.lookup name then return s!"({op}{a})"
  | [a, b] => if let some op := binOps.lookup name then return s!"({a} {op} {b})"
  | _ => pure ()
  match Core.CoreOp.ofString name, as with
  | .numeric ⟨.int, .DivT⟩, [_, _] | .numeric ⟨.int, .SafeDivT⟩, [_, _] =>
    return call (← divTHelper)
  | .numeric ⟨.int, .ModT⟩, [_, _] | .numeric ⟨.int, .SafeModT⟩, [_, _] =>
    return call (← modTHelper)
  | .bv ⟨n, .Concat⟩, [a, b] =>
    let _ := n
    return s!"({a} ++ {b})"
  | .bv ⟨n, .ToUInt⟩, [_] => return call (← bv2natHelper n)
  | .bv ⟨n, .ToInt⟩, [_] =>
    if n == 0 then unsupported "type `bv0`" r
    return call (← sbv2intHelper n)
  | .bv ⟨n, k⟩, _ =>
    match bvSmtOp k with
    | some (op, arity, pred) =>
      if as.length != arity then unsupported s!"partial application of `{name}`" r
      return call (← bvBuiltin op n arity pred)
    | none =>
      if (Core.BvOpKind.names.lookup k).isSome && (toString k).endsWith "Overflow" then
        return call (← bvOverflowHelper k n)
      unsupported s!"bit-vector operator `{name}`" r
  | .bvExtract _ hi lo, [a] =>
    -- Strata's upper bound is inclusive (SMT-LIB `extract`), Boogie's exclusive.
    let ident := !a.front.isDigit && a.all (fun c => c.isAlphanum || c == '$' || c == '_')
    let a := if ident || stripParens a != a then a else s!"({a})"
    return s!"{a}[{hi + 1}:{lo}]"
  | .intToBv n, [_] =>
    if n == 0 then unsupported "type `bv0`" r
    return call (← int2bvHelper n)
  | .map .Select, [m, k] => return s!"{m}[{stripParens k}]"
  | .map .Update, [m, k, v] => return s!"{m}[{stripParens k} := {stripParens v}]"
  | .map .Const, [v] =>
    let some (.tcons "arrow" [vt, mt]) := oty
      | internal s!"`mapConst` without its type"
    let mS ← printTy mt r
    let vS ← printTy vt r
    let key := s!"{mS}"
    let f ← match (← get).constArrays[key]? with
      | some f => pure f
      | none =>
        let f := s!"$mapConst{(← get).constArrays.size + 1}"
        modify fun st => { st with constArrays := st.constArrays.insert key f }
        requireHelper f s!"function \{:const_array} {f}($x: {vS}): {mS};"
        pure f
    return s!"{f}({stripParens v})"
  | _, _ =>
    -- Any other operator of Strata's factory (strings, regular expressions, sequences, sets,
    -- other map operations, ...): an uninterpreted function that names it (step 12).
    match ← opaqueOp name r with
    | some (b, arity) =>
      if as.length != arity then unsupported s!"partial application of `{name}`" r
      return s!"{b}({", ".intercalate (as.map stripParens)})"
    | none =>
      if args.isEmpty then unsupported s!"function or constant `{name}`" r
      else unsupported s!"function `{name}`" r

/-- The value of a ground application `f(c1, ..., cn)` of a `rec` function `f` (Boogie name `b`,
    printed arguments `as`), as the axiom `{:strata_rec_value} f(c1, ..., cn) == v`, which
    `exportProgram` puts after the declarations. It is a true fact about `f`, next to `f`'s
    defining axiom (`emitRecBlock`): a reader that does not use the defining axiom can use these
    values instead.

    Strata's evaluator (`LExpr.evalCounted`, as Strata's own verifier simplifies obligations with
    it) computes `v` on the program after its passes, whose bodies are guarded by their
    `requires` (`if pre then body else f$unguarded(x)`). If the arguments violate `f`'s
    precondition, the value is that of the uninterpreted `f$unguarded`, so no axiom is written;
    precondition elimination has put an `assert` of the precondition before the use.
    An application to arguments that are not closed gets nothing. One whose value the evaluator
    does not compute, within `evalBudget` steps (or `evalDepth` nested calls) or because it gets
    stuck, e.g. at an uninterpreted function, gets `axiom {:strata_rec_no_value "why"} f(c1, ...,
    cn) == f(c1, ..., cn);`, which says nothing about `f` but tells a reader why there is no
    value. Which of these applications Ultimate can handle is decided by the plugin
    (`StrataSupportChecker`). -/
partial def groundFact (name b : String) (oty : Option LMonoTy) (args : List Expr)
    (as : List String) (r : Option Range) : M Unit := do
  let app := s!"{b}({", ".intercalate as})"
  let st ← get
  if st.recFactKeys.contains app then return
  if !args.all isClosed then return
  modify fun st => { st with recFactKeys := st.recFactKeys.insert app }
  let noValue (why : String) : M Unit := do
    let l : Line :=
      { text := s!"axiom \{:strata_rec_no_value {attrString why}} {app} == {app};", range := r }
    modify fun st => { st with recAxioms := st.recAxioms.push l }
  let F ← match st.aux.evalFactory with
    | .ok F => pure (some F)
    | .error msg => do
      noValue s!"application of `rec` function `{name}`: Strata's evaluator is not available ({msg})"
      pure none
  let some F := F | return
  let what := s!"the value of `{name}` at ground arguments"
  let env : Lambda.Env Core.CoreLParams := fun _ => none
  -- Arguments that violate the precondition: no value to state.
  if let some (params, pres) := st.aux.recPre[name]? then
    for pre in pres do
      let pe := LExpr.substFvarsLifting pre (params.zip args)
      match LExpr.evalCounted evalDepth evalBudget F env pe with
      | some (.const _ (.boolConst false), _, _) => return
      | some (.const _ (.boolConst true), _, _) => pure ()
      | _ => return ← noValue s!"{what}: Strata's evaluator does not decide its precondition there"
  let e : Expr := LExpr.mkApp default (.op default ⟨name, ()⟩ oty) args
  match LExpr.evalCounted evalDepth evalBudget F env e with
  | none =>
    noValue s!"{what}: Strata's evaluator does not reach it within {evalBudget} steps"
  | some (_, .outOfFuel, _) =>
    noValue s!"{what}: Strata's evaluator does not reach it within {evalDepth} nested calls"
  | some (v, .value true, _) =>
    if !LExpr.isValue F v then
      return ← noValue s!"{what}: Strata's evaluator gives `{Std.format v}`, which is not a value"
    let (vs, fs) ← withFacts (printExpr [] v r)
    let lines : List Line := (match factConj fs with
      | some f => [{ text := s!"axiom {f};", range := r }]
      | none => []) ++
      [{ text := s!"axiom \{:strata_rec_value} {app} == {stripParens vs};", range := r }]
    modify fun st => { st with recAxioms := st.recAxioms ++ lines.toArray }
  | some (v, _, _) =>
    let at_ := match LExpr.findStuckRedex F v with
      | some e => s!" at `{Std.format e}`"
      | none => ""
    noValue (s!"{what}: Strata's evaluator stops{at_} (an uninterpreted function, a " ++
      s!"violated precondition of a call inside, or more than {evalDepth} nested calls)")

/-- The triggers of a quantifier, as Boogie trigger groups followed by a space. A group is kept
    only if each of its terms applies a function that Boogie does not expand (one without a
    Boogie body) or selects from a map, and the group mentions the quantifier's variable: Ultimate
    expands a function with a body at each use, which would leave a trigger that is not a
    pattern, and a pattern must mention the variable it binds. (A Strata quantifier over several
    variables is nested quantifiers over one each; its triggers are on the innermost.) Triggers
    only guide the solver, so dropping one does not change the meaning. -/
partial def printTriggers (bvs : List String) (tr : Expr) (r : Option Range) : M String := do
  let some groups := triggerGroups tr | return ""
  let mut out := ""
  for g in groups do
    if g.isEmpty then continue
    let ok ← g.allM fun t => do
      match spine t [] with
      | (.op _ o _, _ :: _) =>
        let st ← get
        let base := ((st.factory[o.name]?).bind
          (Strata.DL.Util.FuncAttr.findMonoCopyOf ·.attr)).getD o.name
        return st.uninterp.contains o.name || base == "select"
      | _ => return false
    if !ok || !g.any (mentionsBVar · 0) then continue
    let ts ← g.mapM fun t => do return stripParens (← withFacts (printExpr bvs t r)).1
    out := out ++ s!"\{ {", ".intercalate ts} } "
  return out
end

def printTop (e : Expr) (ctx : Option Range) : M String := do
  return stripParens (← printExpr [] e ctx)

/-! ## Statements -/

/-- The mark of an `assert` that the exporter makes from a CFG block's `@[loopInvariant]`. -/
def cfgInvariantMark : String := "strataToBoogie.loopInvariant"

/-- What a safety property type of Strata (`MetaData.propertyType`) asks for. -/
def propertyText : String → Option String
  | "divisionByZero" => some "divisor is not zero"
  | "arithmeticOverflow" => some "no arithmetic overflow"
  | "outOfBoundsAccess" => some "index in bounds"
  | _ => none

/-- The check text of a check that `precondElim` generates, labelled
    `<context>_calls_<function>_<n>`, to which Strata may add `_<k>` to make it unique. The function
    is the longest prefix of what follows `_calls_` that `isFunc` knows and that is followed by
    `_<digits>` groups only. -/
def precondCheck (isFunc : String → Bool) (lbl : String) (md : MetaData Core.Expression) : String :=
  let parts := lbl.splitOn "_calls_"
  let what := match parts with
    | [] | [_] => "precondition of a function"
    | _ =>
      let groups := (parts.getLastD lbl).splitOn "_"
      -- Candidates, longest first: drop k trailing groups, each of them all digits.
      let cands := (List.range groups.length).filterMap fun k =>
        let dropped := groups.drop (groups.length - k)
        if dropped.all (fun g => !g.isEmpty && g.all Char.isDigit) then
          some ("_".intercalate (groups.take (groups.length - k)))
        else none
      let f := (cands.find? isFunc).getD ((cands.getD 1 (cands.headD "")))
      s!"precondition of {f}"
  let what := match md.getPropertyType.bind propertyText with
    | some p => s!"{what}: {p}"
    | none => what
  s!"check {lbl} ({what})"

/-- The check text of an `assert` with label `lbl`. -/
def assertCheck (lbl : String) (md : MetaData Core.Expression) : M String := do
  if md.isGeneratedBy "precondElim" then
    let st ← get
    let isFunc f := st.factory[f]?.isSome || st.funcs.contains f || st.consts.contains f
    return precondCheck isFunc lbl md
  if md.isGeneratedBy cfgInvariantMark then
    return match (← get).block with
      | some b => s!"loop invariant of block {b}"
      | none => "loop invariant"
  return s!"assertion {lbl}"

def labelAttr (lbl : String) : String :=
  if lbl.isEmpty || lbl.any (fun c => c == '"' || c == '\\' || c == '\n' || c == '\r') then ""
  else s!"\{:label \"{lbl}\"} "

def declareLocal (x : String) (ty : LTy) (r : Option Range) : M String := do
  let .forAll [] mty := ty | unsupported "local variable of a polymorphic type" r
  let tyS ← printTy mty r
  let b ← freshVar (escapeIdent x)
  let l : Line := { text := s!"  var {b}: {tyS};", range := r }
  modify fun s => { s with decls := s.decls.push l }
  bind x b
  recordVar b x "local" r
  return b

def emitCall (pname : String) (args : List (CallArg Core.Expression))
    (md : MetaData Core.Expression) : M Unit := do
  let r ← mdRange md
  let some ci := (← get).procs[pname]? | unsupported s!"call of unknown procedure `{pname}`" r
  let ((ins, outs, frees), fs) ← withFacts do
    let mut ins : Array String := #[]
    let mut outs : Array String := #[]
    for a in args do
      match a with
      | .inArg e =>
        ins := ins.push (← printTop e r)
      | .inoutArg x =>
        let v ← lookupVar x.name r
        ins := ins.push v
        outs := outs.push v
      | .outArg x => outs := outs.push (← lookupVar x.name r)
    if ins.size != ci.inputs.length || outs.size != ci.outputs.length then
      internal s!"call of `{pname}`: argument count does not match its signature"
    -- Strata's caller assumes the callee's free preconditions; Boogie's does not.
    let env := (ci.inputs.zip ins.toList).flatMap fun (x, v) =>
      let v := if v.all (fun c => c.isAlphanum || c == '$' || c == '_') then v else s!"({v})"
      [(x, v), (Core.CoreIdent.oldStr ++ x, v)]
    let frees ← ci.freeRequires.mapM fun fr => withEnv env (printTop fr r)
    return (ins, outs, frees)
  emitFacts fs r
  for f in frees do
    emit s!"assume {f};" r (generated := some "freeRequires")
  let insS := ", ".intercalate ins.toList
  if outs.isEmpty then emit s!"call {ci.bname}({insS});" r
  else emit s!"call {", ".intercalate outs.toList} := {ci.bname}({insS});" r

def emitCmd (c : Core.Command) : M Unit := do
  match c with
  | .call pname _ args md => emitCall pname args md
  | .cmd (.init x ty e md) =>
    let r ← mdRange md
    match e with
    | .det e =>
      -- The initialiser is read before the new name is in scope.
      let (s, fs) ← withFacts (printTop e r)
      emitFacts fs r
      let b ← declareLocal x.name ty r
      emit s!"{b} := {s};" r
    | .nondet =>
      let b ← declareLocal x.name ty r
      emit s!"havoc {b};" r
  | .cmd (.set x e md) =>
    let r ← mdRange md
    let b ← lookupVar x.name r
    match e with
    | .det e =>
      let (s, fs) ← withFacts (printTop e r)
      emitFacts fs r
      emit s!"{b} := {s};" r
    | .nondet => emit s!"havoc {b};" r
  | .cmd (.event .assert lbl b md) =>
    let r ← mdRange md
    let (s, fs) ← withFacts (printTop b r)
    emitFacts fs r
    emit s!"assert {labelAttr lbl}{s};" r (some lbl) (some (← assertCheck lbl md))
  | .cmd (.event .assume _ b md) =>
    let r ← mdRange md
    let (s, fs) ← withFacts (printTop b r)
    emitFacts fs r
    emit s!"assume {s};" r
  -- `cover [l]: b` asks whether some execution reaches it with `b` true. Boogie has no such
  -- statement: it is an `assume true` that changes nothing, marked `{:strata_cover "l", b}`.
  -- Ultimate does not support it (`StrataSupportChecker`).
  | .cmd (.event .cover lbl b md) =>
    let r ← mdRange md
    let (s, _) ← withFacts (printTop b r)
    emit s!"assume \{:strata_cover {attrString lbl}, {s}} true;" r (some lbl)

/-- Whether `ss` contains `exit lbl` that leaves the block labelled `lbl`
    enclosing `ss` (not a nested block with the same label). -/
partial def exitsTo (lbl : String) (ss : List Core.Statement) : Bool :=
  ss.any fun s => match s with
    | .exit l _ => l == lbl
    | .block l b _ => l != lbl && exitsTo lbl b
    | .ite _ t e _ => exitsTo lbl t || exitsTo lbl e
    | .loop _ _ _ b _ => exitsTo lbl b
    | .cmd _ => false

def printGuard (g : ExprOrNondet Core.Expression) (r : Option Range) : M String :=
  match g with
  | .det e => printTop e r
  | .nondet => return "*"

mutual
partial def emitStmts (ss : List Core.Statement) : M Unit := ss.forM emitStmt

partial def emitStmt (s : Core.Statement) : M Unit := do
  match s with
  | .cmd c => emitCmd c
  | .block lbl ss md =>
    let r ← mdRange md
    if exitsTo lbl ss then
      let ex ← freshLabel s!"{escapeIdent lbl}$exit"
      modify fun st => { st with exits := (lbl, ex) :: st.exits }
      withScope (emitStmts ss)
      modify fun st => { st with exits := st.exits.drop 1 }
      -- A label as last statement of a block is fine for Ultimate's parser.
      emitLabel ex r
    else
      withScope (emitStmts ss)
  | .ite c t e md =>
    let r ← mdRange md
    let (cs, fs) ← withFacts (printGuard c r)
    emitFacts fs r
    emit s!"if ({cs}) \{" r
    indented (withScope (emitStmts t))
    if e.isEmpty then emit "}" r
    else
      emit "} else {" r
      indented (withScope (emitStmts e))
      emit "}" r
  | .loop g measure invs body md =>
    let r ← mdRange md
    -- The guard, the invariants and the measure are read at the loop head. Their facts are
    -- assumed on both ways there: before the loop and at the end of the body.
    let ((gs, invLines, ms), fs) ← withFacts do
      let gs ← printGuard g r
      let invLines ← invs.mapM fun (lbl, inv) => do
        let ir ← exprRange inv r
        let lbl := if lbl.isEmpty then none else some lbl
        let chk := match lbl with | some l => s!"loop invariant {l}" | none => "loop invariant"
        return (s!"  invariant {← printTop inv ir};", ir, lbl, chk)
      -- The measure is read in the scope of the loop, before the body's locals.
      let ms ← measure.mapM fun m => do
        let mr ← exprRange m r
        return (← printExpr [] m mr, mr)
      return (gs, invLines, ms)
    emitFacts fs r
    emit s!"while ({gs})" r
    for (text, ir, lbl, chk) in invLines do
      emit text ir lbl (some chk)
    emit "{" r
    indented do
      match ms with
      | none =>
        withScope (emitStmts body)
        emitFacts fs r
      | some (ms, mr) =>
        let d ← freshGenVar "$dec"
        let l : Line := { text := s!"  var {d}: int;", range := mr }
        modify fun st => { st with decls := st.decls.push l }
        recordVar d "decreases" "measure" mr
        emit s!"{d} := {stripParens ms};" mr (generated := some "measure")
        emit s!"assert {d} >= 0;" mr (some "measure_lb")
          (some "check measure_lb (the decreases measure of the loop is not negative)")
        withScope (emitStmts body)
        emitFacts fs r
        emit s!"assert {ms} < {d};" mr (some "measure_decrease")
          (some "check measure_decrease (the decreases measure of the loop decreases)")
          (value := true)
    emit "}" r
  | .exit lbl md =>
    let r ← mdRange md
    match (← get).exits.lookup lbl with
    | some ex => emit s!"goto {ex};" r
    | none => unsupported s!"`exit {lbl}` outside a block labelled `{lbl}`" r
end

/-! ## CFG bodies -/

def cfgLabel (l : String) (r : Option Range) : M String := do
  match (← get).cfgLabels.lookup l with
  | some b => return b
  | none => unsupported s!"goto to unknown block `{l}`" r

def isTrueLit (e : Expr) : Bool :=
  match e with
  | .const _ (.boolConst true) => true
  | _ => false

def emitTransfer (blk : String) (t : TransferCmd String Core.Expression) : M Unit := do
  match t with
  | .finish md => emit "return;" (← mdRange md)
  | .goto .nondet lt lf md =>
    let r ← mdRange md
    emit s!"goto {← cfgLabel lt r}, {← cfgLabel lf r};" r
  | .goto (.det c) lt lf md =>
    let r ← mdRange md
    if lt == lf && isTrueLit c then
      emit s!"goto {← cfgLabel lt r};" r
    else
      let (cs, fs) ← withFacts (printExpr [] c r)
      emitFacts fs r
      let (tl, fl) ← match ← freshLabels [s!"{blk}$t", s!"{blk}$f"] with
        | [tl, fl] => pure (tl, fl)
        | _ => internal "freshLabels"
      emit s!"goto {tl}, {fl};" r
      emitLabel tl r
      emit s!"assume {stripParens cs};" r (value := true)
      emit s!"goto {← cfgLabel lt r};" r
      emitLabel fl r
      emit s!"assume !{cs};" r (value := true)
      emit s!"goto {← cfgLabel lf r};" r

def loopInvariants (md : MetaData Core.Expression) : List Expr :=
  md.toList.filterMap fun elem =>
    match elem.fld, elem.value with
    | .label "loopInvariant", .expr e => some e
    | _, _ => none

def emitCfg (g : DetCFG Core.Expression Core.Command) (r : Option Range) : M Unit := do
  let mut labels := []
  for (l, _) in g.blocks do
    let b := escapeIdent l
    labels := labels ++ [(l, b)]
    modify fun st => { st with usedLabels := st.usedLabels.insert b }
  modify fun st => { st with cfgLabels := labels }
  match g.blocks.head? with
  | some (l, _) => if l != g.entry then emit s!"goto {← cfgLabel g.entry r};" r
  | none => internal "CFG without blocks"
  -- Blocks are read in order; a variable is visible in the blocks after it.
  for (l, blk) in g.blocks do
    let b ← cfgLabel l r
    let tr ← mdRange blk.transfer.md
    modify fun st => { st with block := some l }
    emitLabel b tr
    for inv in loopInvariants blk.md do
      let ir ← exprRange inv r
      emit s!"assert {labelAttr "loopInvariant"}{← printTop inv ir};" ir (some "loopInvariant")
        (some s!"loop invariant of block {l}")
    for c in blk.cmds do emitCmd c
    emitTransfer b blk.transfer
  modify fun st => { st with block := none }

/-! ## Procedures -/

/-- The contract clauses in order: `requires` (true) first, then `ensures`. -/
def specLines (p : Core.Procedure) : List (Bool × String × Core.Procedure.Check) :=
  p.spec.preconditions.toList.map (fun (l, c) => (true, l, c)) ++
  p.spec.postconditions.toList.map (fun (l, c) => (false, l, c))

/-- The contract of `p`, one clause per line. `requires` reads `reqEnv`, `ensures` reads
    `ensEnv`. A `requires` is checked at each call, an `ensures` at the end of the body; free
    clauses are not checked. -/
def emitContract (p : Core.Procedure) (reqEnv ensEnv : List (String × String))
    (r : Option Range) : M Unit := do
  for (isReq, lbl, chk) in specLines p do
    let cr ← mdRange chk.md
    let cr := if cr.isSome then cr else r
    let env := if isReq then reqEnv else ensEnv
    let (free, checked) := match chk.attr with | .Free => ("free ", false) | .Default => ("", true)
    let (e, fs) ← withFacts (withEnv env (printExpr [] chk.expr cr))
    let kw := if isReq then "requires" else "ensures"
    let text := if isReq then s!"precondition {lbl} of {p.header.name.name}"
      else s!"postcondition {lbl}"
    -- Datatype facts: assumed where the clause is assumed, and a hypothesis where it is checked.
    let e := match factConj fs with
      | some f => if checked then s!"{f} ==> {e}" else s!"{f} && {e}"
      | none => stripParens e
    if let some f := factConj fs then
      if checked then emit s!"  free {kw} {f};" cr
    emit s!"  {free}{kw} {e};" cr (some lbl) (if checked then some text else none)


def blankLine : M Unit := modify fun st => { st with out := st.out.push { text := "" } }

/-- Start a new procedure: fresh variable and label sets. Parameters and locals avoid the
    names of the global constants. -/
def resetProcState : M Unit :=
  modify fun st => { st with usedVars := st.globalVars, usedLabels := {}, decls := #[],
                             exits := [], cfgLabels := [], counter := 0, scopes := [], vars := #[] }

/-- Record the Boogie procedure `bname` with the variables recorded since `resetProcState`. -/
def recordProc (bname name kind : String) (r : Option Range) : M Unit :=
  modify fun st =>
    let p : ProcNames := { bname, info := { name, kind, line := r.map (·.startLine) },
                           vars := st.vars }
    { st with procNames := st.procNames.push p }

/-- A procedure. With a body, it is verified as an entry point (Ultimate's library mode), and
    callers enter that body. Bodyless, it is a contract-only declaration. `opaque` with a body,
    it is both: a contract-only `P` that callers use, and `P$body` with the same contract and
    the body, verified on its own. -/
def emitProc (p : Core.Procedure) (md : MetaData Core.Expression) : M Unit := do
  let r ← mdRange md
  let name := p.header.name.name
  -- A top-level block command is a procedure without a name, parameters or contract
  -- (`translateBlockCommand`), and Strata verifies it as one. It becomes `$block1`, ... .
  let isBlock := name.isEmpty
  let tvs := p.header.typeArgs
  let ins := p.header.inputs.toList
  let outs := p.header.outputs.toList
  resetProcState
  modify fun st => { st with tyScope := tvs }
  -- Parameters. `out y` is an output `y`; `inout x` is an input `x$in` and an output `x`.
  let mut outParams : Array String := #[]
  let mut outEnv : List (String × String) := []
  let inNames := ins.map (·.1.name)
  for (y, ty) in outs do
    let tyS ← printTy ty r
    let b ← freshVar (escapeIdent y.name)
    outParams := outParams.push s!"{b}: {tyS}"
    outEnv := outEnv ++ [(y.name, b)]
    recordVar b y.name (if inNames.contains y.name then "inout" else "out") r
  let mut inParams : Array String := #[]
  let mut reqEnv : List (String × String) := []
  let mut bodyEnv : List (String × String) := []
  let mut inoutInits : Array (String × String) := #[]
  for (x, ty) in ins do
    let tyS ← printTy ty r
    let mut b := ""
    if let some o := outEnv.lookup x.name then
      b ← freshVar s!"{o}$in"
      inoutInits := inoutInits.push (o, b)
      bodyEnv := bodyEnv ++ [(Core.CoreIdent.oldStr ++ x.name, b)]
      recordVar b x.name "inoutEntry" r
    else
      b ← freshVar (escapeIdent x.name)
      bodyEnv := bodyEnv ++ [(x.name, b), (Core.CoreIdent.oldStr ++ x.name, b)]
      recordVar b x.name "in" r
    inParams := inParams.push s!"{b}: {tyS}"
    reqEnv := reqEnv ++ [(x.name, b), (Core.CoreIdent.oldStr ++ x.name, b)]
  bodyEnv := bodyEnv ++ outEnv
  let bname ← if isBlock then do
      modify fun st => { st with blocks := st.blocks + 1 }
      pure s!"$block{(← get).blocks}"
    else pure (escapeIdent name)
  let kind := if isBlock then "block" else "procedure"
  -- `{:strata_block}`: a top-level block command.
  let battr := if isBlock then "{:strata_block} " else ""
  -- Type parameters: `procedure P<a>(x: a)`. Ultimate does not support them
  -- (`StrataSupportChecker`).
  let sig := typeArgsString tvs ++ s!"({", ".intercalate inParams.toList})" ++
    (if outParams.isEmpty then "" else s!" returns ({", ".intercalate outParams.toList})")
  if p.body.isAbstract then
    emit s!"procedure {bname}{sig};" r
    emitContract p reqEnv bodyEnv r
    recordProc bname name "procedure" r
    modify fun st => { st with tyScope := [] }
    return
  let isOpaque := p.body.isOpaqueWithBody
  if isOpaque then
    -- Callers know an opaque procedure only through its contract.
    emit s!"procedure {bname}{sig};" r
    emitContract p reqEnv bodyEnv r
    recordProc bname name "procedure" r
    blankLine
    emit s!"procedure {bname}$body{sig}" r
  else
    emit s!"procedure {battr}{bname}{sig}" r
  emitContract p reqEnv bodyEnv r
  -- Body: generate it first, then put the hoisted locals in front of it.
  let saved := (← get).out
  modify fun st => { st with out := #[], indent := 1, scopes := [bodyEnv] }
  for (o, i) in inoutInits do
    emit s!"{o} := {i};" r (generated := some "inoutEntry")
  match p.body with
  | .structured ss _ => withScope (emitStmts ss)
  | .cfg g _ => withScope (emitCfg g r)
  | .abstract => pure ()
  let bodyLines := (← get).out
  let decls := (← get).decls
  modify fun st => { st with out := saved, indent := 0 }
  emit "{" r
  modify fun st => { st with out := st.out ++ decls ++ bodyLines }
  emit "}" r
  if isOpaque then recordProc s!"{bname}$body" name "opaqueBody" r
  else recordProc bname (if isBlock then "top-level block" else name) kind r
  modify fun st => { st with tyScope := [] }


/-- Whether a lemma is a check that Strata generates: a termination or well-formedness lemma. -/
def isGeneratedLemma (md : MetaData Core.Expression) : Bool :=
  md.isGeneratedBy "termCheck" || md.isGeneratedBy "precondElim" || md.terminationObligation?.isSome

/-- A lemma `L` becomes a procedure `lemma$L` that asserts it. It is never assumed elsewhere. -/
def emitLemma (l : Core.Lemma) (md : MetaData Core.Expression) (r : Option Range) : M Unit := do
  resetProcState
  modify fun st => { st with tyScope := l.typeArgs }
  let er ← exprRange l.e r
  let (e, fs) ← withFacts (printTop l.e er)
  let bname := s!"lemma${escapeIdent l.name}"
  let st ← get
  let isFunc f := st.factory[f]?.isSome || st.funcs.contains f || st.consts.contains f
  let chk := if md.isGeneratedBy "precondElim" then precondCheck isFunc l.name md
    else s!"lemma {l.name}"
  -- `{:strata_generated}`: a check that Strata generates (termination, well-formedness);
  -- `{:strata_termination}`: a termination lemma of a `rec` function, whose hypotheses about the
  -- rank functions the plugin may drop (`StrataSupportChecker`).
  let attrs := (if isGeneratedLemma md then "{:strata_generated} " else "") ++
    (if md.isGeneratedBy "termCheck" then "{:strata_termination} " else "")
  emit s!"procedure {attrs}{bname}{typeArgsString l.typeArgs}()" r
  emit "{" r
  if let some f := factConj fs then emit s!"  assume {f};" er (generated := some "datatypeFacts")
  emit s!"  assert {labelAttr l.name}{e};" er (some l.name) (some chk)
  emit "}" r
  recordProc bname l.name "lemma" r
  modify fun st => { st with tyScope := [] }


/-- Checks every function declaration needs. After precondition elimination no function has
    `requires`. Type parameters remain when the program is not monomorphized (`runPasses`). -/
def checkFunc (f : Core.Function) (r : Option Range) : M Unit := do
  let name := f.name.name
  if !f.preconditions.isEmpty then
    internal s!"function `{name}` still has `requires` after precondition elimination"
  if f.isConstr || !f.axioms.isEmpty then unsupported s!"function `{name}`" r

/-- The parameters of `f`: Strata name, Boogie name and Boogie type. They avoid the names of the
    global constants. -/
def funcParams (f : Core.Function) (r : Option Range) : M (List (String × String × String)) := do
  let globals := (← get).globalVars
  f.inputs.toList.mapM fun (x, ty) => do
    let tyS ← printTy ty r
    let px := escapeIdent x.name
    let px := if globals.contains px then s!"{px}$v2" else px
    return (x.name, px, tyS)

def paramList (ps : List (String × String × String)) : String :=
  ", ".intercalate (ps.map fun (_, b, t) => s!"{b}: {t}")

/-- A function that is not recursive. Without parameters it is a constant, which may have a
    value. With parameters and a body it is a Boogie function with that body, which Ultimate
    expands at each use. -/
def emitFunc (f : Core.Function) (r : Option Range) : M Unit := do
  let name := f.name.name
  checkFunc f r
  if f.isRecursive || f.measure.isSome then unsupported s!"function `{name}`" r
  modify fun st => { st with tyScope := f.typeArgs }
  let outTy ← printTy f.output r
  let b := escapeIdent name
  let tas := typeArgsString f.typeArgs
  -- A polymorphic function without parameters cannot be a Boogie constant: it is a function
  -- `f<a>(): a`, applied as `f()`.
  let asConst := f.inputs.isEmpty && f.typeArgs.isEmpty
  recordGlobal b name (if asConst then "constant" else "function") r
  if asConst then
    emit s!"const {b}: {outTy};" r
    match f.body with
    | some v =>
      let vr ← exprRange v r
      let (vs, fs) ← withFacts (printExpr [] v vr)
      if let some f := factConj fs then emit s!"axiom {f};" vr
      emit s!"axiom {b} == {vs};" vr
    | none => pure ()
    modify fun st => { st with consts := st.consts.insert name b,
                               globalVars := st.globalVars.insert b }
  else
    let ps ← funcParams f r
    match f.body with
    | none =>
      emit s!"function {b}{tas}({paramList ps}): {outTy};" r
      modify fun st => { st with uninterp := st.uninterp.insert name }
    | some body =>
      let br ← exprRange body r
      -- The facts of the body's terms are assumed where the function is applied (`printApp`).
      let (bs, _) ← withFacts (withEnv (ps.map fun (x, px, _) => (x, px)) (printTop body br))
      emit s!"function {b}{tas}({paramList ps}): {outTy} \{ {bs} }" r
      modify fun st => { st with bodies := st.bodies.insert name (ps.map (·.1), body) }
    modify fun st => { st with funcs := st.funcs.insert name (b, f.inputs.length) }
  modify fun st => { st with tyScope := [] }

/-- A block of `rec` functions (also mutual). Each function is declared without a Boogie body,
    which Ultimate would expand without end, and marked `{:strata_rec}` (`{:strata_rec
    "unverified"}` if Strata checks no termination for it). Its definition follows as a marked
    axiom, after all functions of the block:
    `axiom {:strata_rec_def "f"} (forall x: int :: f(x) == body);`, with the body as Strata's
    passes leave it (guarded by the function's `requires`). The values of its ground applications
    are added as facts (`groundFact`). Strata's termination and well-formedness lemmas for the
    block come before it and are exported as lemma procedures. Which of this Ultimate can use is
    decided by the plugin (`StrataSupportChecker`); a defining axiom gives correct verdicts, but
    z3 builds no model for one (PLAN.md, step 4). -/
def emitRecBlock (funcs : List Core.Function) (r : Option Range) : M Unit := do
  for f in funcs do checkFunc f r
  let mut defs : Array (String × List (String × String × String) × Core.Function) := #[]
  for f in funcs do
    modify fun st => { st with tyScope := f.typeArgs }
    let ps ← funcParams f r
    let b := escapeIdent f.name.name
    let attr := if Strata.DL.Util.FuncAttr.hasUnverified f.attr then "{:strata_rec \"unverified\"}"
      else "{:strata_rec}"
    emit s!"function {attr} {b}{typeArgsString f.typeArgs}({paramList ps}): {← printTy f.output r};" r
    recordGlobal b f.name.name "function" r
    modify fun st => { st with funcs := st.funcs.insert f.name.name (b, f.inputs.length),
                               recs := st.recs.insert f.name.name }
    defs := defs.push (b, ps, f)
  for (b, ps, f) in defs do
    let some body := f.body | continue
    let br ← exprRange body r
    -- The definition of a polymorphic function quantifies over its type parameters too.
    modify fun st => { st with inRecDef := true, tyScope := f.typeArgs }
    let (bs, _) ← withFacts (withEnv (ps.map fun (x, px, _) => (x, px)) (printTop body br))
    modify fun st => { st with inRecDef := false, tyScope := [] }
    let app := s!"{b}({", ".intercalate (ps.map (·.2.1))})"
    if ps.isEmpty then
      emit s!"axiom \{:strata_rec_def {attrString b}} {app} == {bs};" br
    else
      emit (s!"axiom \{:strata_rec_def {attrString b}} " ++
        s!"(forall{typeArgsString f.typeArgs} {paramList ps} :: {app} == {bs});") br

/-- A block of (mutually recursive) datatypes. For `datatype List { Nil(), Cons(head : int,
    tail : List) }`:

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

    Constructors, testers and selectors are uninterpreted. What they mean is stated by the facts
    `DtInfo.wf` (a value is built by exactly one constructor, from its own fields) and
    `DtInfo.con` (tester and selector values of a constructor application), which the exporter
    assumes for the terms the program mentions (see "Datatype facts"), and by the axiom about the
    nullary constructors. They hold for every value of Strata's datatypes, a term algebra, with any
    value for a selector of another constructor (as in SMT-LIB), for `D$tag` the number of the
    constructor and for `D$size` the height (counting the fields of the block's types; only a
    recursive block has sizes). The sizes give acyclicity for the terms the program mentions:
    `l == Cons(1, l)` implies `size(l) > size(l)`.
    The safe selector `List..head` and the unsafe `List..head!` are the same function; the check of
    the safe one is an `assert` that `precondElim` added. The facts are written out rather than
    being functions with a body, because Ultimate expands those, and the expanded statements would
    no longer be hidden in counterexamples. -/
def emitDatatypes (block : List (LDatatype Unit)) (r : Option Range) : M Unit := do
  -- A datatype with type parameters, `List a`, has a type constructor with parameters and
  -- polymorphic functions: `function Cons<a>(hd: a, tl: List a): List a`, and its nullary
  -- constructors are functions too, `Nil<a>(): List a`, applied as `Nil()`. It gets no facts, and
  -- Ultimate does not support it (`StrataSupportChecker`).
  -- The markers say what the declarations stand for: `{:strata_datatype}` on the type,
  -- `{:strata_constructor}`, `{:strata_tester}`, `{:strata_selector}` on its functions,
  -- `{:strata_rank}` on the size function, which stands for Strata's `adtRank`.
  for d in block do
    let ps := String.join (d.typeArgs.map (" " ++ escapeIdent ·))
    emit s!"type \{:strata_datatype} {escapeIdent d.name}{ps};" r
    modify fun st => { st with types := st.types.insert d.name }
  -- A field of one of the block's types makes the block recursive; its values then get a size.
  let inBlock (ty : LMonoTy) : Option String := match ty with
    | .tcons n [] => if block.any (·.name == n) then some s!"{escapeIdent n}$size" else none
    | _ => none
  let recursive := block.any fun d => d.constrs.any fun c => c.args.any fun (_, ty) =>
    (inBlock ty).isSome
  let st0 ← get
  -- Finite datatypes: those whose fields are `bool`, bit vectors or finite datatypes, of an
  -- earlier block or of this one (the least fixed point, so a recursive type is not finite).
  let mut finiteTys : List String := []
  for _ in block do
    for d in block do
      let fin := d.constrs.all fun c => c.args.all fun (_, ty) => match ty with
        | .tcons "bool" [] | .bitvec _ => true
        | .tcons n [] =>
          finiteTys.contains n || (st0.datatypes[n]?.map (·.hasFiniteValues)).getD false
        | _ => false
      if fin && !finiteTys.contains d.name then finiteTys := d.name :: finiteTys
  for d in block do
    let bd := escapeIdent d.name
    -- The type parameters, as type arguments of the functions, and the type of the values.
    let poly := !d.typeArgs.isEmpty
    let tas := typeArgsString d.typeArgs
    modify fun st => { st with tyScope := d.typeArgs }
    let bty ← printTy (.tcons d.name (d.typeArgs.map LMonoTy.ftvar)) r
    let tag := s!"{bd}$tag"
    if d.constrs.length > 1 then emit s!"function {tag}{tas}($x: {bty}): int;" r
    let size := if recursive then some s!"{bd}$size" else none
    if let some sz := size then emit s!"function \{:strata_rank} {sz}{tas}($x: {bty}): int;" r
    let isFinite := finiteTys.contains d.name
    let ctors : List CtorInfo := d.constrs.map fun c =>
      { bname := escapeIdent c.name.name, tester := escapeIdent c.testerName,
        sels := c.args.map fun (x, _) => escapeIdent (destructorFuncName d x),
        recFields := c.args.zipIdx.filterMap fun ((_, ty), k) => (inBlock ty).map (k, ·),
        dtFields := c.args.zipIdx.filterMap fun ((_, ty), k) => match ty with
          | .tcons n [] =>
            if (inBlock ty).isSome || st0.datatypes.contains n then some (k, n) else none
          | _ => none }
    let info : DtInfo :=
      { name := d.name, bname := bd, tag, size, hasFiniteValues := isFinite, ctors }
    -- The facts are about values of a datatype without parameters only.
    if !poly then modify fun st => { st with datatypes := st.datatypes.insert d.name info }
    for (c, i) in d.constrs.zipIdx do
      let bc := escapeIdent c.name.name
      recordGlobal bc c.name.name "constructor" r
      if !poly then modify fun st => { st with ctors := st.ctors.insert c.name.name (info, i) }
      if c.args.isEmpty && !poly then
        emit s!"const \{:strata_constructor} {bc}: {bd};" r
        modify fun st => { st with consts := st.consts.insert c.name.name bc,
                                   globalVars := st.globalVars.insert bc }
      else
        let globals := (← get).globalVars
        let ps ← c.args.mapM fun (x, ty) => do
          let px := escapeIdent x.name
          return s!"{if globals.contains px then s!"{px}$v2" else px}: {← printTy ty r}"
        emit s!"function \{:strata_constructor} {bc}{tas}({", ".intercalate ps}): {bty};" r
        modify fun st => { st with funcs := st.funcs.insert c.name.name (bc, c.args.length),
                                   uninterp := st.uninterp.insert c.name.name }
    for c in d.constrs do
      let bt := escapeIdent c.testerName
      emit s!"function \{:strata_tester} {bt}{tas}($x: {bty}): bool;" r
      recordGlobal bt c.testerName "tester" r
      modify fun st => { st with funcs := st.funcs.insert c.testerName (bt, 1),
                                 uninterp := st.uninterp.insert c.testerName }
    for c in d.constrs do
      for (x, ty) in c.args do
        let sel := destructorFuncName d x
        let bs := escapeIdent sel
        if (← get).funcs.contains sel then
          unsupported s!"datatype `{d.name}`: two constructors have a field `{x.name}`" r
        emit s!"function \{:strata_selector} {bs}{tas}($x: {bty}): {← printTy ty r};" r
        recordGlobal bs sel "selector" r
        -- `D..f!` has no precondition, and is the same function.
        for n in [sel, unsafeDestructorFuncName d x] do
          modify fun st => { st with funcs := st.funcs.insert n (bs, 1),
                                     uninterp := st.uninterp.insert n }
    -- The tester values of the nullary constructors. These axioms belong to the type: only the
    -- declarations after it can mention its constructors, so Strata's axiom scope is no issue.
    modify fun st => { st with tyScope := [] }
    for (c, i) in d.constrs.zipIdx do
      if c.args.isEmpty && !poly then
        let bc := escapeIdent c.name.name
        let testers := info.ctors.zipIdx.map fun (c', j) =>
          if j == i then s!"{c'.tester}({bc})" else s!"!{c'.tester}({bc})"
        let tagEq := if d.constrs.length > 1 then [s!"{tag}({bc}) == {i}"] else []
        -- Not `== 0`: `D$size` stands for Strata's `adtRank` too (see `emitLemma`), of which
        -- the rank axioms say only this.
        let sizeEq := match size with | some sz => [s!"{sz}({bc}) >= 0"] | none => []
        emit s!"axiom {" && ".intercalate (tagEq ++ testers ++ sizeEq)};" r

def emitDecl (d : Core.Decl) : M Unit := do
  let r ← mdRange d.metadata
  match d with
  | .proc p md => emitProc p md
  | .lemma l md => emitLemma l md r
  -- Strata applies an axiom or `distinct` only to the procedures and lemmas declared after it
  -- (Strata's generated lemmas included), Boogie to all of them. `{:strata_axiom}` and
  -- `{:strata_distinct}` keep that meaning: the declarations are written in Strata's order, and
  -- the plugin decides what to do with one after a procedure (`StrataSupportChecker`).
  | .ax a _ =>
    let (e, fs) ← withFacts (printTop a.e r)
    if let some f := factConj fs then emit s!"axiom {f};" r
    emit s!"axiom \{:strata_axiom} {e};" r (some a.name)
  | .distinct n es _ =>
    let (ss, fs) ← withFacts (es.toArray.mapM (printExpr [] · r))
    if let some f := factConj fs then emit s!"axiom {f};" r
    for hi : i in [0:ss.size] do
      for hj : j in [i+1:ss.size] do
        emit s!"axiom \{:strata_distinct} {ss[i]} != {ss[j]};" r (some n.name)
  | .type (.con tc) _ =>
    -- `type T a b;`: Ultimate does not support type parameters (`StrataSupportChecker`).
    emit s!"type {escapeIdent tc.name}{String.join (tc.params.map (" " ++ escapeIdent ·))};" r
    modify fun st => { st with types := st.types.insert tc.name }
  | .type (.syn s) _ =>
    -- Type checking has expanded the synonym everywhere; it is kept to expand any type left.
    modify fun st => { st with synonyms := st.synonyms.insert s.name (s.typeArgs, s.type) }
  | .type (.data block) _ => emitDatatypes block r
  | .func f _ =>
    -- Strata's rank function of a datatype `D` (`D..adtRank`) is `D$size`, if `D` has one.
    let st ← get
    let size := (st.aux.rankFuncs[f.name.name]?).bind fun d => (st.datatypes[d]?).bind (·.size)
    match size with
    | some sz => modify fun st => { st with funcs := st.funcs.insert f.name.name (sz, 1) }
    | none => emitFunc f r
  | .recFuncBlock fs _ => emitRecBlock fs r

def procInfo (p : Core.Procedure) : ProcInfo :=
  { bname := escapeIdent p.header.name.name
    inputs := p.header.inputs.toList.map (·.1.name)
    outputs := p.header.outputs.toList.map (·.1.name)
    freeRequires := p.spec.preconditions.toList.filterMap fun (_, c) =>
      match c.attr with | .Free => some c.expr | .Default => none
    polymorphic := !p.header.typeArgs.isEmpty }

def exportProgram (fm : Lean.FileMap) (factory : @Lambda.Factory Core.CoreLParams)
    (prog : Core.Program) (aux : RecAux := {}) : Except Err Output := do
  let go : M Unit := do
    for d in prog.decls do
      if let .proc p _ := d then
        modify fun st => { st with procs := st.procs.insert p.header.name.name (procInfo p) }
    -- Procedures and lemmas are separated by a blank line from what surrounds them.
    let mut prevBig := false
    for d in prog.decls do
      let big := match d with | .proc .. | .lemma .. => true | _ => false
      if !(← get).out.isEmpty && (big || prevBig) then blankLine
      prevBig := big
      emitDecl d
  let ((), st) ← go.run { fm, factory, aux }
  -- The helper declarations go first, the values of ground applications of `rec` functions last.
  let out := if st.recAxioms.isEmpty then st.out else st.out.push { text := "" } ++ st.recAxioms
  let lines := if st.helpers.isEmpty then out else st.helpers.push { text := "" } ++ out
  return { lines, procs := st.procNames, globals := st.globalNames }

/-- Census mode: every unsupported construct of the program, in order, instead of only the first.
    Each one is recorded and the export goes on with a default value in its place, so a construct
    can also cause follow-up entries (a `type variable` inside a polymorphic procedure, say). A
    declaration whose export fails anyway (an internal error, possibly a consequence of such a
    default) is skipped; its message is in the second component, and the constructs recorded in
    it before the failure are lost. Nothing is written; the result is for measuring coverage
    (`docs/strata-frontend/census.md`), never for verification. -/
def censusProgram (fm : Lean.FileMap) (factory : @Lambda.Factory Core.CoreLParams)
    (prog : Core.Program) (aux : RecAux := {}) :
    Array (String × Option Range) × Array String := Id.run do
  let mut st : St := { fm, factory, aux, census := true }
  for d in prog.decls do
    if let .proc p _ := d then
      st := { st with procs := st.procs.insert p.header.name.name (procInfo p) }
  let mut failed : Array String := #[]
  for d in prog.decls do
    match (emitDecl d).run st with
    | .ok ((), st') => st := st'
    | .error (.internal m) => failed := failed.push m
    | .error (.unsupported m r) => st := { st with found := st.found.push (m, r) }
  return (st.found, failed)

end StrataToBoogie
