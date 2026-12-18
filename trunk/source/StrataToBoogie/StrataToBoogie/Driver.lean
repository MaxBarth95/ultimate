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
      entries := entries.push (toString (i + 1), obj)
  let procs := out.procs.map fun p => (p.bname, p.toJson)
  let globals := out.globals.map fun (b, n) => (b, n.toJson)
  return "{\n" ++ ",\n".intercalate [jsonSection "lines" entries, jsonSection "procedures" procs,
    jsonSection "globals" globals] ++ "\n}\n"

/-- Each `@[loopInvariant = (e)]` of a CFG block becomes `assert [loopInvariant]: e` at the start
    of the block, which is how the exporter writes it anyway. Precondition elimination refuses a
    block that still has the annotation, and checks the asserted expression like any other. -/
def hoistCfgInvariants (prog : Core.Program) : Core.Program :=
  { prog with decls := prog.decls.map fun d => match d with
    | .proc p md =>
      match p.body with
      | .cfg g o =>
        let uri := (Imperative.getFileRange md).map (·.file)
        let blocks := g.blocks.map fun (l, blk) =>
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
        .proc { p with body := .cfg { g with blocks } o } md
      | _ => d
    | d => d }

inductive PassErr where
  | unsupported (msg : String) (range : Option Range)
  | user (msg : String) (range : Option Range)
  | internal (msg : String)

/-- Strata's passes that the exporter runs on the type-checked program, in Strata's own order
    (`Core.passiveVCGenMiddle`): termination lemmas for `rec` functions, precondition
    elimination (function `requires` and safe operators become asserts and lemmas, a recursive
    body is guarded by its `requires`), then monomorphization of polymorphic functions. Calls
    and loops are kept. -/
def runPasses (prog : Core.Program) (fm : Lean.FileMap := default) :
    IO (Except PassErr (Core.Program × @Lambda.Factory Core.CoreLParams)) := do
  -- `monomorphizeFunctions` requires monomorphic procedures and lemmas.
  let polyCheck (p : Core.Program) : Option PassErr := p.decls.findSome? fun d =>
    match d with
    | .proc q md => if q.header.typeArgs.isEmpty then none else
        some (.unsupported "polymorphic procedure" (mdRangeOf fm md))
    | .lemma l md => if l.typeArgs.isEmpty then none else
        some (.unsupported "polymorphic lemma" (mdRangeOf fm md))
    | _ => none
  if let some e := polyCheck prog then return .error e
  let prog := hoistCfgInvariants prog
  let init := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let phases := [Core.eraseAscriptionsPipelinePhase, Core.termCheckPipelinePhase,
                 Core.precondElimPipelinePhase .lemmas]
  let r ← (Core.runTransforms prog phases (initState := init)).toBaseIO
  let (prog, st) ← match r with
    | .ok r => pure r
    | .error m =>
      return .error (.user m.message (Range.ofSourceRange fm m.fileRange.range))
  -- The well-formedness lemmas of a polymorphic function are polymorphic.
  if let some e := polyCheck prog then
    let e := match e with
      | .unsupported _ r =>
        .unsupported ("polymorphic `rec` function, or polymorphic function with partial " ++
          "operators in its body: Strata's termination or well-formedness lemmas for it are " ++
          "polymorphic, and only functions are monomorphized") r
      | e => e
    return .error e
  let r ← (Core.runTransforms prog [Core.monomorphizeFunctionsPipelinePhase]
    (initState := st)).toBaseIO
  match r with
  | .ok (prog, st) => return .ok (prog, st.factory)
  | .error m => return .error (.unsupported m.message (Range.ofSourceRange fm m.fileRange.range))

def run (inFile outFile : String) : IO UInt32 := do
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
      diagnostic "type" m.message (Range.ofSourceRange fm m.fileRange.range)
      return exitUserError
  -- Strata's own passes, as Lean functions (see README.md, "Strata passes").
  let (prog, factory) ← match ← runPasses prog fm with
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
  -- Export.
  match exportProgram fm factory prog with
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
  | [inFile, outFile] =>
    try run inFile outFile
    catch e =>
      diagnostic "internal" s!"internal error: {e}" none
      return exitInternal
  | _ =>
    IO.eprintln "usage: strataToBoogie <in.core.st> <out.bpl>"
    return exitUsage

end StrataToBoogie
