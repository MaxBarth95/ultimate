program Core;

// Strata monomorphizes functions only, so a datatype with type parameters is rejected (exit 4).
datatype Pair (a : Type) { MkPair(fst : a, snd : a) };
procedure P(p : Pair int) { assert [f]: Pair..fst(p) == Pair..fst(p); };
