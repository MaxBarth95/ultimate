program Core;

// A datatype with type parameters gets polymorphic functions; the plugin rejects it, once.
datatype Pair (a : Type) { MkPair(fst : a, snd : a) };
procedure P(p : Pair int) { assert [f]: Pair..fst(p) == Pair..fst(p); };
