//#Unsafe
program Core;

// The frame condition of Strata-Solidity in miniature (pruning.md, part 3): a `forall` over a
// record and an enum in a function body. `o` is a map index, so its expansion would leave
// `h[MkObj(o$ref, o$tag)]`, a datatype term that needs facts for all values, and `o` stays; `f`
// is expanded. The plugin inlines `frame` into the postcondition, which `Write` proves, a place
// where the checker accepts a `forall` over a datatype. Before, the function body was rejected.
// strata verify: [frame] unknown (a real violation: self != MkObj(0, T1)).
datatype Tag { T1(), T2() };
datatype Obj { MkObj(ref : int, tag : Tag) };
datatype Fld { F1(), F2() };
function frame(h : Map Obj (Map Fld int), h2 : Map Obj (Map Fld int), self : Obj) : bool {
  forall o : Obj :: forall f : Fld :: (if !(o == self) then h[o][f] == h2[o][f] else true)
}

procedure Write(h : Map Obj (Map Fld int), self : Obj, out h2 : Map Obj (Map Fld int))
spec { ensures [frame]: frame(h, h2, self); }
{
  h2 := h[MkObj(0, T1) := h[MkObj(0, T1)][F1 := 1]];
};
