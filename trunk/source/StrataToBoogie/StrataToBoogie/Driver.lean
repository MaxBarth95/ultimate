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

/-- The source map: `.bpl` line (1-based, as a string key) to Strata range,
    one entry per line, in line order. -/
def sourceMap (lines : Array Line) : String := Id.run do
  let mut entries : Array String := #[]
  for h : i in [0:lines.size] do
    let l := lines[i]
    if let some r := l.range then
      let mut obj := r.toJson
      if let some lbl := l.label then obj := obj.setObjVal! "label" (Lean.toJson lbl)
      entries := entries.push s!"  \"{i + 1}\": {obj.compress}"
  if entries.isEmpty then return "{}\n"
  return "{\n" ++ ",\n".intercalate entries.toList ++ "\n}\n"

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
  -- Export.
  match exportProgram fm prog with
  | .error (.unsupported msg r) =>
    diagnostic "unsupported" s!"unsupported: {msg}" r
    return exitUnsupported
  | .error (.internal msg) =>
    diagnostic "internal" s!"internal error: {msg}" none
    return exitInternal
  | .ok lines =>
    let text := lines.foldl (init := "") fun acc l => acc ++ l.text ++ "\n"
    IO.FS.writeFile outFile text
    IO.FS.writeFile (outFile ++ ".map.json") (sourceMap lines)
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
