/-
  Boogie identifiers for Strata names.

  The renaming is reversible (see README.md, "Identifiers"):
  * `A-Z a-z 0-9 _` are kept, except a leading digit;
  * every other character `c` becomes `$HH` (two upper-case hex digits) when
    `c < 0x100`, and `$UHHHHHH` (six upper-case hex digits) otherwise;
  * a result that is a Boogie keyword or a bit-vector type name (`bv32`) gets
    the suffix `$k`.
  An escaped name therefore never contains `$` followed by a lower-case letter.
  Names the exporter generates use exactly that form (`x$in`, `x$v2`,
  `lbl$exit1`, `b$t1`, `$dec1`, `x$q0`, `P$body`, `lemma$L`), so they cannot
  clash with a Strata name.
-/
namespace StrataToBoogie

def boogieKeywords : List String :=
  ["type", "const", "function", "axiom", "var", "procedure", "implementation",
   "finite", "unique", "complete", "returns", "where", "free", "ensures",
   "requires", "modifies", "invariant", "assume", "assert", "havoc", "async",
   "call", "fork", "join", "if", "then", "else", "while", "break", "return",
   "goto", "atomic", "assign", "old", "forall", "exists", "bool", "int", "real",
   "false", "true"]

private def hexDigits (n width : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n) |>.toUpper
  "".pushn '0' (width - s.length) ++ s

private def isBvTypeName (s : String) : Bool :=
  s.startsWith "bv" && s.length > 2 && (s.drop 2).all Char.isDigit

private def keptChar (c : Char) : Bool :=
  (c.isAlpha && c.toNat < 128) || c.isDigit || c == '_'

private def escapeChar (c : Char) : String :=
  if c.toNat < 0x100 then "$" ++ hexDigits c.toNat 2
  else "$U" ++ hexDigits c.toNat 6

/-- The Boogie identifier of the Strata name `s` (non-empty). -/
def escapeIdent (s : String) : String := Id.run do
  let mut out := ""
  let mut first := true
  for c in s.toList do
    if keptChar c && !(first && c.isDigit) then out := out.push c
    else out := out ++ escapeChar c
    first := false
  if boogieKeywords.contains out || isBvTypeName out then out := out ++ "$k"
  return out

end StrataToBoogie
