/-
  `strataToBoogie <in.core.st> <out.bpl>`: parse and type-check a Strata Core
  program with Strata's own code, then write `out.bpl` and `out.bpl.map.json`.

  Diagnostics go to stdout, one JSON object per line:
  `{"severity": "error", "kind": ..., "message": ..., "range": {...}}`, where
  `kind` is `syntax`, `type`, `unsupported` or `internal` and `range` is
  optional.

  Exit codes: 0 ok, 1 parse or type error, 2 usage error, 3 internal error,
  4 unsupported construct.
-/
import Strata.Languages.Core.Verifier
import StrataToBoogie.Export

open Strata
open StrataDDM.Elab (LoadedDialects)

namespace StrataToBoogie

def exitOk : UInt32 := 0
def exitUserError : UInt32 := 1
def exitUsage : UInt32 := 2
def exitInternal : UInt32 := 3
def exitUnsupported : UInt32 := 4

def diagnostic (kind message : String) (range : Option Range) (severity := "error") :
    IO Unit := do
  let fields := [("severity", Lean.toJson severity), ("kind", Lean.toJson kind),
                 ("message", Lean.toJson message)] ++
    (match range with | some r => [("range", r.toJson)] | none => [])
  IO.println (Lean.Json.mkObj fields).compress

/-- A JSON object with one member per line, in the given order. -/
def jsonSection (name : String) (entries : Array (String × Lean.Json)) : String :=
  let body := entries.toList.map fun (k, v) => s!"    {(Lean.toJson k).compress}: {v.compress}"
  if body.isEmpty then s!"  \"{name}\": \{}"
  else s!"  \"{name}\": \{\n" ++ ",\n".intercalate body ++ "\n  }"

/-- The source map (see README.md, "Usage"): `lines` maps each `.bpl` line (1-based, as a string
    key) to its Strata range, `procedures` and `globals` map Boogie identifiers to Strata
    names. -/
def sourceMap (out : Output) : String := Id.run do
  let mut entries : Array (String × Lean.Json) := #[]
  for h : i in [0:out.lines.size] do
    let l := out.lines[i]
    if let some r := l.range then
      let mut obj := r.toJson
      if let some lbl := l.label then obj := obj.setObjVal! "label" (Lean.toJson lbl)
      if let some c := l.check then obj := obj.setObjVal! "check" (Lean.toJson c)
      if let some g := l.generated then obj := obj.setObjVal! "generated" (Lean.toJson g)
      if l.value then obj := obj.setObjVal! "value" (Lean.toJson true)
      entries := entries.push (toString (i + 1), obj)
  let procs := out.procs.map fun p => (p.bname, p.toJson)
  let globals := out.globals.map fun (b, n) => (b, n.toJson)
  return "{\n" ++ ",\n".intercalate [jsonSection "lines" entries, jsonSection "procedures" procs,
    jsonSection "globals" globals] ++ "\n}\n"

/-- Each `@[loopInvariant = (e)]` of a CFG block becomes `assert [loopInvariant]: e` at the start
    of the block, which is how the exporter writes it anyway. Precondition elimination refuses a
    block that still has the annotation, and checks the asserted expression like any other.

    As Strata's `cfgLoopElim` does, the annotations of a block that is not reachable from the
    entry are dropped first: no execution reaches the block, so its invariants are never checked
    or assumed. On a reachable block, an annotation that is not an expression
    (`@[loopInvariant = "y >= 0"]`) is an error, with Strata's message. -/
def hoistCfgInvariants (prog : Core.Program) (fm : Lean.FileMap) :
    Except (String × Option Range) Core.Program := do
  let decls ← prog.decls.mapM fun d => match d with
    | .proc p md =>
      match p.body with
      | .cfg g o => do
        let uri := (Imperative.getFileRange md).map (·.file)
        let reachable := g.reachableLabels
        for (l, blk) in g.blocks do
          if reachable.contains l &&
              blk.md.loopInvariantValues.any (fun v => match v with | .expr _ => false | _ => true) then
            throw (s!"procedure '{p.header.name.name}': the `loopInvariant` metadata of block " ++
              s!"'{l}' must be an expression, `@[loopInvariant = (e)]`", mdRangeOf fm md)
        let blocks := g.blocks.map fun (l, blk) =>
          let blk := if reachable.contains l then blk
            else { blk with md := blk.md.filter fun e => match e.fld with
              | .label "loopInvariant" => false
              | _ => true }
          let invs := loopInvariants blk.md
          if invs.isEmpty then (l, blk) else
          let asserts : List Core.Command := invs.map fun inv =>
            let imd : Imperative.MetaData Core.Expression :=
              match uri with
              | some u => if inv.metadata.isSynthesized then .empty
                          else Imperative.MetaData.ofSourceRange u inv.metadata.range
              | none => .empty
            .cmd (.event .assert "loopInvariant" inv (imd.markGenerated cfgInvariantMark))
          let md' := blk.md.filter fun e => match e.fld with
            | .label "loopInvariant" => false
            | _ => true
          (l, { blk with cmds := asserts ++ blk.cmds, md := md' })
        pure (.proc { p with body := .cfg { g with blocks } o } md)
      | _ => pure d
    | d => pure d
  return { prog with decls }

inductive PassErr where
  | unsupported (msg : String) (range : Option Range)
  | user (msg : String) (range : Option Range)
  | internal (msg : String)

/-- Strata's passes that the exporter runs on the type-checked program, in Strata's own order
    (`Core.passiveVCGenMiddle`): termination lemmas for `rec` functions, precondition
    elimination (function `requires` and safe operators become asserts and lemmas, a recursive
    body is guarded by its `requires`), then monomorphization of polymorphic functions. Calls
    and loops are kept.

    In census mode (`--all-unsupported`) a polymorphic procedure or lemma is recorded in the third
    component instead of failing, and left out of monomorphization: the census does not look
    inside it, and a call of it is reported by the export as a call of an unknown procedure. A
    failing monomorphization is recorded as well, and the program goes on unmonomorphized. -/
def runPasses (prog : Core.Program) (fm : Lean.FileMap := default) (census := false) :
    IO (Except PassErr (Core.Program × @Lambda.Factory Core.CoreLParams ×
      Array (String × Option Range))) := do
  -- `monomorphizeFunctions` requires monomorphic procedures and lemmas.
  let polyOf (d : Core.Decl) : Option (String × Option Range) := match d with
    | .proc q md => if q.header.typeArgs.isEmpty then none else
        some ("polymorphic procedure", mdRangeOf fm md)
    | .lemma l md => if l.typeArgs.isEmpty then none else
        some ("polymorphic lemma", mdRangeOf fm md)
    | _ => none
  let polyCheck (p : Core.Program) : Option PassErr :=
    (p.decls.findSome? polyOf).map fun (m, r) => .unsupported m r
  let mut found : Array (String × Option Range) := #[]
  if census then
    found := found ++ (prog.decls.filterMap polyOf).toArray
  else if let some e := polyCheck prog then return .error e
  let prog ← match hoistCfgInvariants prog fm with
    | .ok p => pure p
    | .error (msg, r) => return .error (.user msg r)
  let init := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let phases := [Core.eraseAscriptionsPipelinePhase, Core.termCheckPipelinePhase,
                 Core.precondElimPipelinePhase .lemmas]
  let r ← (Core.runTransforms prog phases (initState := init)).toBaseIO
  let (prog, st) ← match r with
    | .ok r => pure r
    | .error m =>
      return .error (.user m.message (Range.ofSourceRange fm m.fileRange.range))
  -- The well-formedness lemmas of a polymorphic function are polymorphic.
  let genMsg := "polymorphic `rec` function, or polymorphic function with partial " ++
    "operators in its body: Strata's termination or well-formedness lemmas for it are " ++
    "polymorphic, and only functions are monomorphized"
  let mut prog := prog
  if census then
    let polys := prog.decls.filterMap polyOf
    -- What the first pass recorded is not recorded twice.
    let known := (found.map (·.2)).toList
    found := found ++ (polys.filterMap fun (_, r) =>
      if known.contains r then none else some (genMsg, r)).toArray
    prog := { prog with decls := prog.decls.filter fun d => (polyOf d).isNone }
  else if let some e := polyCheck prog then
    let e := match e with
      | .unsupported _ r => .unsupported genMsg r
      | e => e
    return .error e
  let r ← (Core.runTransforms prog [Core.monomorphizeFunctionsPipelinePhase]
    (initState := st)).toBaseIO
  match r with
  | .ok (mono, st) => return .ok (mono, st.factory, found)
  | .error m =>
    let e := (m.message, Range.ofSourceRange fm m.fileRange.range)
    if census then return .ok (prog, st.factory, found.push e)
    return .error (.unsupported e.1 e.2)

/-- What the exporter needs about `rec` functions (`RecAux`): `prog` is the type-checked program,
    `passed` the program after Strata's passes.
    - The rank functions are the functions `D..adtRank` (or `D..adtRank_k`) of one parameter of a
      datatype `D` that `termCheck` added: bodyless, not declared in `prog`.
    - The preconditions of the `rec` functions, from `prog`: precondition elimination has turned
      them into guards of the bodies in `passed`.
    - The factory of Strata's evaluator for `passed`, as Strata's concrete interpreter builds it
      (`Program.run`), with every non-recursive function with a body unfolded at each call
      (`inlineBodiedFunctions`). -/
def recAux (prog passed : Core.Program) : RecAux := Id.run do
  let before : Std.HashSet String := .ofList (prog.decls.flatMap fun d => d.funcNames.map (·.name))
  let mut rankFuncs : Std.HashMap String String := {}
  for d in passed.decls do
    if let .func f _ := d then
      if before.contains f.name.name || f.body.isSome then continue
      match f.inputs.values, f.output with
      | [.tcons dt []], .tcons "int" [] =>
        if f.name.name.startsWith (Lambda.adtRankFuncName dt) then
          rankFuncs := rankFuncs.insert f.name.name dt
      | _, _ => pure ()
  let mut recPre : Std.HashMap String (List Core.CoreIdent × List Core.Expression.Expr) := {}
  for d in prog.decls do
    if let .recFuncBlock fs _ := d then
      for f in fs do
        recPre := recPre.insert f.name.name (f.inputs.keys, f.preconditions.map (·.expr))
  let evalFactory := if recPre.isEmpty then .error "no rec function" else
    match Core.Program.run (Core.Program.inlineBodiedFunctions passed) with
    | .ok E => .ok E.exprEnv.config.factory
    | .error m => .error (toString m.message)
  return { rankFuncs, recPre, evalFactory }

/-- `--all-unsupported`: every unsupported construct, one diagnostic each, then exit 4, or 0 when
    there is none (see `censusProgram`). Parse and type errors are reported as in `run`. A
    declaration that the census had to skip gets a diagnostic of kind `census-skipped`. -/
def reportCensus (fm : Lean.FileMap) (typed prog : Core.Program)
    (factory : @Lambda.Factory Core.CoreLParams) (fromPasses : Array (String × Option Range)) :
    IO UInt32 := do
  let (found, failed) := censusProgram fm factory prog (recAux typed prog)
  let found := fromPasses ++ found
  for (msg, r) in found do diagnostic "unsupported" s!"unsupported: {msg}" r
  for m in failed do diagnostic "census-skipped" s!"declaration skipped: {m}" none
  return if found.isEmpty then exitOk else exitUnsupported

def run (inFile outFile : String) (census := false) : IO UInt32 := do
  let text ← IO.FS.readFile inFile
  let inputCtx := Lean.Parser.mkInputContext text inFile
  let fm := inputCtx.fileMap
  let dctx := LoadedDialects.builtin.addDialect! Core
  let leanEnv ← Lean.mkEmptyEnvironment 0
  -- Parse.
  let pgm ← match StrataDDM.Elab.elabProgram dctx leanEnv inputCtx with
    | .ok pgm => pure pgm
    | .error errors =>
      for e in errors do
        let msg := (← e.data.toString).trimAscii.toString
        let endPos := e.endPos.getD e.pos
        let r : Range := { startLine := e.pos.line, startColumn := e.pos.column + 1,
                           endLine := endPos.line, endColumn := endPos.column + 1 }
        diagnostic "syntax" msg (some r)
      return exitUserError
  if pgm.dialect != "Core" then
    diagnostic "syntax" s!"expected a Strata Core program, got dialect `{pgm.dialect}`" none
    return exitUserError
  -- Translate to Core and type-check, as `strata verify --type-check` does.
  let (prog, errors) := Core.getProgram pgm inputCtx
  if !errors.isEmpty then
    for e in errors do diagnostic "type" e none
    return exitUserError
  let prog ← match _root_.Core.typeCheck _root_.Core.VerifyOptions.quiet prog with
    | .ok p => pure p
    | .error m =>
      let r := Range.ofSourceRange fm m.fileRange.range
      -- Strata's own test for a program written for its heap API (`--heap-api on`): the error
      -- names hosted heap vocabulary (`Heap`, `Ref`, `Field`, ...) that the program does not
      -- declare. The exporter has no such option.
      let msg := toString m.message
      let hinted := toString (Core.Heap.Hosting.withHostedHint prog m).message
      if hinted != msg then
        let hint := (hinted.drop msg.length).toString.trimAscii.toString
        let name := ((hint.splitOn " is hosted heap vocabulary").headD "").trimAscii.toString
        diagnostic "unsupported" (s!"unsupported: the heap API (`{name}` is Strata's hosted " ++
          s!"heap vocabulary, which `strata verify --heap-api on` provides; Strata's type error " ++
          s!"without it: {msg})") r
        return exitUnsupported
      diagnostic "type" m.message r
      return exitUserError
  -- Strata's own passes, as Lean functions (see README.md, "Strata passes").
  let typed := prog
  let (prog, factory, fromPasses) ← match ← runPasses prog fm census with
    | .ok p => pure p
    | .error (.unsupported msg r) =>
      diagnostic "unsupported" s!"unsupported: {msg}" r
      return exitUnsupported
    | .error (.internal msg) =>
      diagnostic "internal" s!"internal error: {msg}" none
      return exitInternal
    | .error (.user msg r) =>
      diagnostic "type" msg r
      return exitUserError
  -- Debugging aid: the program as the Strata passes leave it, which is what gets exported.
  if let some path := (← IO.getEnv "STRATA_TO_BOOGIE_DUMP") then
    IO.FS.writeFile path (toString (Std.format prog) ++ "\n")
  if census then return ← reportCensus fm typed prog factory fromPasses
  -- Export.
  match exportProgram fm factory prog (recAux typed prog) with
  | .error (.unsupported msg r) =>
    diagnostic "unsupported" s!"unsupported: {msg}" r
    return exitUnsupported
  | .error (.internal msg) =>
    diagnostic "internal" s!"internal error: {msg}" none
    return exitInternal
  | .ok out =>
    let text := out.lines.foldl (init := "") fun acc l => acc ++ l.text ++ "\n"
    IO.FS.writeFile outFile text
    IO.FS.writeFile (outFile ++ ".map.json") (sourceMap out)
    return exitOk

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--all-unsupported", inFile] =>
    try run inFile "" (census := true)
    catch e =>
      diagnostic "internal" s!"internal error: {e}" none
      return exitInternal
  | [inFile, outFile] =>
    try run inFile outFile
    catch e =>
      diagnostic "internal" s!"internal error: {e}" none
      return exitInternal
  | _ =>
    IO.eprintln "usage: strataToBoogie <in.core.st> <out.bpl>"
    IO.eprintln "       strataToBoogie --all-unsupported <in.core.st>"
    return exitUsage

end StrataToBoogie
