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
deriving Inhabited

inductive Err where
  /-- A construct outside the supported subset (exit code 4). -/
  | unsupported (msg : String) (range : Option Range)
  /-- A bug of the exporter or an unexpected program shape (exit code 3). -/
  | internal (msg : String)

abbrev Expr := Core.Expression.Expr

/-- What a caller needs to know about a procedure. -/
structure ProcInfo where
  bname : String
  inputs : List String
  outputs : List String
  freeRequires : List Expr
  polymorphic : Bool

structure St where
  fm : Lean.FileMap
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
  /-- The first procedure or lemma declared so far, if any (its range). After it, an axiom
      would no longer have Strata's scope. -/
  firstProcOrLemma : Option (Option Range) := none

abbrev M := StateT St (Except Err)

def unsupported (msg : String) (r : Option Range) : M α := throw (.unsupported msg r)
def internal (msg : String) : M α := throw (.internal msg)

def mdRange (md : MetaData Core.Expression) : M (Option Range) := do
  match getFileRange md with
  | some fr => return Range.ofSourceRange (← get).fm fr.range
  | none => return none

/-- The range of an expression, or `dflt` when it has none. -/
def exprRange (e : Expr) (dflt : Option Range) : M (Option Range) := do
  let m := e.metadata
  if m.isSynthesized then return dflt
  match Range.ofSourceRange (← get).fm m.range with
  | some r => return some r
  | none => return dflt

def emit (text : String) (r : Option Range) (label : Option String := none) : M Unit :=
  modify fun s =>
    let l : Line := { text := "".pushn ' ' (2 * s.indent) ++ text, range := r, label := label }
    { s with out := s.out.push l }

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

/-! ## Types and expressions -/

def printTy (t : LMonoTy) (r : Option Range) : M String := do
  match t with
  | .tcons "int" [] => return "int"
  | .tcons "bool" [] => return "bool"
  | .tcons n [] =>
    if (← get).types.contains n then return escapeIdent n
    else unsupported s!"type `{Std.format t}`" r
  | _ => unsupported s!"type `{Std.format t}`" r

def binOps : List (String × String) :=
  [("Int.Add", "+"), ("Int.Sub", "-"), ("Int.Mul", "*"), ("Int.Div", "/"),
   ("Int.Mod", "%"), ("Int.Lt", "<"), ("Int.Le", "<="), ("Int.Gt", ">"),
   ("Int.Ge", ">="), ("Bool.And", "&&"), ("Bool.Or", "||"),
   ("Bool.Implies", "==>"), ("Bool.Equiv", "<==>")]

def unOps : List (String × String) := [("Int.Neg", "-"), ("Bool.Not", "!")]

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
    | _ => unsupported "literal of a type other than int and bool" r
  | .bvar _ i =>
    match bvs[i]? with
    | some n => return n
    | none => internal s!"unbound de Bruijn index {i}"
  | .read _ x _ => lookupVar x.name r
  | .eq _ a b => return s!"({← printExpr bvs a r} == {← printExpr bvs b r})"
  | .ite _ c t f =>
    return s!"(if {← printExpr bvs c r} then {← printExpr bvs t r} else {← printExpr bvs f r})"
  | .quant _ k name ty _trigger body =>
    -- Triggers are hints only; they are dropped.
    let some ty := ty | unsupported "quantifier without a type annotation" r
    let tyS ← printTy ty r
    let base := if name.isEmpty then "" else escapeIdent name
    let n := s!"{base}$q{bvs.length}"
    let kw := match k with | .all => "forall" | .exist => "exists"
    return s!"({kw} {n}: {tyS} :: {← printExpr (n :: bvs) body r})"
  | .abs .. => unsupported "lambda expression" r
  | .op _ o _ =>
    match (← get).consts[o.name]? with
    | some b => return b
    | none => unsupported s!"function or constant `{o.name}`" r
  | .app .. =>
    let (f, args) := spine e []
    if let .op _ o _ := f then
      if let some (b, arity) := (← get).funcs[o.name]? then
        if args.length != arity then
          unsupported s!"partial application of function `{o.name}`" r
        let as ← args.mapM fun a => do return stripParens (← printExpr bvs a r)
        return s!"{b}({", ".intercalate as})"
    match f, args with
    | .op _ o _, [.eq _ a b] =>
      if o.name == "Bool.Not" then
        return s!"({← printExpr bvs a r} != {← printExpr bvs b r})"
      else unsupported s!"function `{o.name}`" r
    | .op _ o _, [a] =>
      match unOps.lookup o.name with
      | some op => return s!"({op}{← printExpr bvs a r})"
      | none => unsupported s!"function `{o.name}`" r
    | .op _ o _, [a, b] =>
      match binOps.lookup o.name with
      | some op => return s!"({← printExpr bvs a r} {op} {← printExpr bvs b r})"
      | none => unsupported s!"function `{o.name}`" r
    | .op _ o _, _ => unsupported s!"function `{o.name}`" r
    | _, _ => unsupported "application of a non-function" r

def printTop (e : Expr) (ctx : Option Range) : M String := do
  return stripParens (← printExpr [] e ctx)

/-! ## Statements -/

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
  return b

def emitCall (pname : String) (args : List (CallArg Core.Expression))
    (md : MetaData Core.Expression) : M Unit := do
  let r ← mdRange md
  let some ci := (← get).procs[pname]? | unsupported s!"call of unknown procedure `{pname}`" r
  if ci.polymorphic then unsupported s!"call of polymorphic procedure `{pname}`" r
  let mut ins : Array String := #[]
  let mut outs : Array String := #[]
  for a in args do
    match a with
    | .inArg e => ins := ins.push (← printTop e r)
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
  for fr in ci.freeRequires do
    let s ← withEnv env (printTop fr r)
    emit s!"assume {s};" r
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
      let s ← printTop e r
      let b ← declareLocal x.name ty r
      emit s!"{b} := {s};" r
    | .nondet =>
      let b ← declareLocal x.name ty r
      emit s!"havoc {b};" r
  | .cmd (.set x e md) =>
    let r ← mdRange md
    let b ← lookupVar x.name r
    match e with
    | .det e => emit s!"{b} := {← printTop e r};" r
    | .nondet => emit s!"havoc {b};" r
  | .cmd (.event .assert lbl b md) =>
    let r ← mdRange md
    emit s!"assert {labelAttr lbl}{← printTop b r};" r (some lbl)
  | .cmd (.event .assume _ b md) =>
    let r ← mdRange md
    emit s!"assume {← printTop b r};" r
  | .cmd (.event .cover _ _ md) => unsupported "`cover`" (← mdRange md)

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
    emit s!"if ({← printGuard c r}) \{" r
    indented (withScope (emitStmts t))
    if e.isEmpty then emit "}" r
    else
      emit "} else {" r
      indented (withScope (emitStmts e))
      emit "}" r
  | .loop g measure invs body md =>
    let r ← mdRange md
    emit s!"while ({← printGuard g r})" r
    for (lbl, inv) in invs do
      let ir ← exprRange inv r
      emit s!"  invariant {← printTop inv ir};" ir (if lbl.isEmpty then none else some lbl)
    emit "{" r
    indented do
      match measure with
      | none => withScope (emitStmts body)
      | some m =>
        let mr ← exprRange m r
        -- The measure is read in the scope of the loop, before the body's locals.
        let ms ← printExpr [] m mr
        let d ← freshGenVar "$dec"
        let l : Line := { text := s!"  var {d}: int;", range := mr }
        modify fun st => { st with decls := st.decls.push l }
        emit s!"{d} := {stripParens ms};" mr
        emit s!"assert {d} >= 0;" mr (some "measure_lb")
        withScope (emitStmts body)
        emit s!"assert {ms} < {d};" mr (some "measure_decrease")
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
      let cs ← printExpr [] c r
      let (tl, fl) ← match ← freshLabels [s!"{blk}$t", s!"{blk}$f"] with
        | [tl, fl] => pure (tl, fl)
        | _ => internal "freshLabels"
      emit s!"goto {tl}, {fl};" r
      emitLabel tl r
      emit s!"assume {stripParens cs};" r
      emit s!"goto {← cfgLabel lt r};" r
      emitLabel fl r
      emit s!"assume !{cs};" r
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
    emitLabel b tr
    for inv in loopInvariants blk.md do
      let ir ← exprRange inv r
      emit s!"assert {labelAttr "loopInvariant"}{← printTop inv ir};" ir (some "loopInvariant")
    for c in blk.cmds do emitCmd c
    emitTransfer b blk.transfer

/-! ## Procedures -/

/-- The contract clauses in order: `requires` (true) first, then `ensures`. -/
def specLines (p : Core.Procedure) : List (Bool × String × Core.Procedure.Check) :=
  p.spec.preconditions.toList.map (fun (l, c) => (true, l, c)) ++
  p.spec.postconditions.toList.map (fun (l, c) => (false, l, c))

/-- The contract of `p`, one clause per line. `requires` reads `reqEnv`, `ensures` reads
    `ensEnv`. -/
def emitContract (p : Core.Procedure) (reqEnv ensEnv : List (String × String))
    (r : Option Range) : M Unit := do
  for (isReq, lbl, chk) in specLines p do
    let cr ← mdRange chk.md
    let cr := if cr.isSome then cr else r
    let env := if isReq then reqEnv else ensEnv
    let e ← withEnv env (printTop chk.expr cr)
    let free := match chk.attr with | .Free => "free " | .Default => ""
    let kw := if isReq then "requires" else "ensures"
    emit s!"  {free}{kw} {e};" cr (some lbl)

def blankLine : M Unit := modify fun st => { st with out := st.out.push { text := "" } }

/-- Start a new procedure: fresh variable and label sets. Parameters and locals avoid the
    names of the global constants. -/
def resetProcState : M Unit :=
  modify fun st => { st with usedVars := st.globalVars, usedLabels := {}, decls := #[],
                             exits := [], cfgLabels := [], counter := 0, scopes := [] }

/-- A procedure. With a body, it is verified as an entry point (Ultimate's library mode), and
    callers enter that body. Bodyless, it is a contract-only declaration. `opaque` with a body,
    it is both: a contract-only `P` that callers use, and `P$body` with the same contract and
    the body, verified on its own. -/
def emitProc (p : Core.Procedure) (md : MetaData Core.Expression) : M Unit := do
  let r ← mdRange md
  let name := p.header.name.name
  if name.isEmpty then unsupported "top-level block command" r
  if !p.header.typeArgs.isEmpty then unsupported "polymorphic procedure" r
  let ins := p.header.inputs.toList
  let outs := p.header.outputs.toList
  resetProcState
  -- Parameters. `out y` is an output `y`; `inout x` is an input `x$in` and an output `x`.
  let mut outParams : Array String := #[]
  let mut outEnv : List (String × String) := []
  for (y, ty) in outs do
    let tyS ← printTy ty r
    let b ← freshVar (escapeIdent y.name)
    outParams := outParams.push s!"{b}: {tyS}"
    outEnv := outEnv ++ [(y.name, b)]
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
    else
      b ← freshVar (escapeIdent x.name)
      bodyEnv := bodyEnv ++ [(x.name, b), (Core.CoreIdent.oldStr ++ x.name, b)]
    inParams := inParams.push s!"{b}: {tyS}"
    reqEnv := reqEnv ++ [(x.name, b), (Core.CoreIdent.oldStr ++ x.name, b)]
  bodyEnv := bodyEnv ++ outEnv
  let bname := escapeIdent name
  let sig := s!"({", ".intercalate inParams.toList})" ++
    (if outParams.isEmpty then "" else s!" returns ({", ".intercalate outParams.toList})")
  if p.body.isAbstract then
    emit s!"procedure {bname}{sig};" r
    emitContract p reqEnv bodyEnv r
    return
  if p.body.isOpaqueWithBody then
    -- Callers know an opaque procedure only through its contract.
    emit s!"procedure {bname}{sig};" r
    emitContract p reqEnv bodyEnv r
    blankLine
    emit s!"procedure {bname}$body{sig}" r
  else
    emit s!"procedure {bname}{sig}" r
  emitContract p reqEnv bodyEnv r
  -- Body: generate it first, then put the hoisted locals in front of it.
  let saved := (← get).out
  modify fun st => { st with out := #[], indent := 1, scopes := [bodyEnv] }
  for (o, i) in inoutInits do
    emit s!"{o} := {i};" r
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

/-- A lemma `L` becomes a procedure `lemma$L` that asserts it. It is never assumed elsewhere. -/
def emitLemma (l : Core.Lemma) (r : Option Range) : M Unit := do
  if !l.typeArgs.isEmpty then unsupported "polymorphic lemma" r
  resetProcState
  let er ← exprRange l.e r
  let e ← printTop l.e er
  emit s!"procedure lemma${escapeIdent l.name}()" r
  emit "{" r
  emit s!"  assert {labelAttr l.name}{e};" er (some l.name)
  emit "}" r

/-- Strata applies an axiom only to the procedures and lemmas declared after it, Boogie to all
    of them. An axiom after the first procedure or lemma is therefore rejected. -/
def checkAxiomScope (what : String) (r : Option Range) : M Unit := do
  if let some pr := (← get).firstProcOrLemma then
    let at_ := match pr with | some pr => s!" (line {pr.startLine})" | none => ""
    unsupported (s!"{what} after the first procedure or lemma{at_}: Strata applies it only to " ++
      "later declarations, Boogie to all of them; declare it before every procedure and lemma") r

/-- A function without a body. Without parameters it is a constant, which may have a value. -/
def emitFunc (f : Core.Function) (r : Option Range) : M Unit := do
  let name := f.name.name
  if !f.typeArgs.isEmpty then unsupported "polymorphic function" r
  if f.isRecursive then unsupported "`rec` function" r
  if !f.preconditions.isEmpty then unsupported "function with `requires`" r
  if f.isConstr || !f.axioms.isEmpty || f.measure.isSome then
    unsupported s!"function `{name}`" r
  let outTy ← printTy f.output r
  let b := escapeIdent name
  if f.inputs.isEmpty then
    emit s!"const {b}: {outTy};" r
    match f.body with
    | some v =>
      let vr ← exprRange v r
      emit s!"axiom {b} == {← printExpr [] v vr};" vr
    | none => pure ()
    modify fun st => { st with consts := st.consts.insert name b,
                               globalVars := st.globalVars.insert b }
  else
    if f.body.isSome then unsupported "function with a body" r
    let globals := (← get).globalVars
    let mut params : Array String := #[]
    for (x, ty) in f.inputs.toList do
      let tyS ← printTy ty r
      let px := escapeIdent x.name
      let px := if globals.contains px then s!"{px}$v2" else px
      params := params.push s!"{px}: {tyS}"
    emit s!"function {b}({", ".intercalate params.toList}): {outTy};" r
    modify fun st => { st with funcs := st.funcs.insert name (b, f.inputs.length) }

def emitDecl (d : Core.Decl) : M Unit := do
  let r ← mdRange d.metadata
  let markProcOrLemma : M Unit := modify fun st =>
    if st.firstProcOrLemma.isSome then st else { st with firstProcOrLemma := some r }
  match d with
  | .proc p md =>
    emitProc p md
    markProcOrLemma
  | .lemma l _ =>
    emitLemma l r
    markProcOrLemma
  | .ax a _ =>
    checkAxiomScope "axiom" r
    emit s!"axiom {← printTop a.e r};" r (some a.name)
  | .distinct n es _ =>
    checkAxiomScope "`distinct`" r
    let ss ← es.toArray.mapM (printExpr [] · r)
    for hi : i in [0:ss.size] do
      for hj : j in [i+1:ss.size] do
        emit s!"axiom {ss[i]} != {ss[j]};" r (some n.name)
  | .type (.con tc) _ =>
    if !tc.params.isEmpty then unsupported "type with parameters" r
    emit s!"type {escapeIdent tc.name};" r
    modify fun st => { st with types := st.types.insert tc.name }
  | .type (.syn _) _ => unsupported "type synonym" r
  | .type (.data _) _ => unsupported "datatype" r
  | .func f _ => emitFunc f r
  | .recFuncBlock _ _ => unsupported "`rec` function" r

def procInfo (p : Core.Procedure) : ProcInfo :=
  { bname := escapeIdent p.header.name.name
    inputs := p.header.inputs.toList.map (·.1.name)
    outputs := p.header.outputs.toList.map (·.1.name)
    freeRequires := p.spec.preconditions.toList.filterMap fun (_, c) =>
      match c.attr with | .Free => some c.expr | .Default => none
    polymorphic := !p.header.typeArgs.isEmpty }

def exportProgram (fm : Lean.FileMap) (prog : Core.Program) : Except Err (Array Line) := do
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
  let ((), st) ← go.run { fm }
  return st.out

end StrataToBoogie
