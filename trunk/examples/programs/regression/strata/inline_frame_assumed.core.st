//#Unsupported
//#Result: unsupported: `forall` over `Obj` in an `ensures` of a procedure without a body, which callers assume
program Core;

// The frame condition of `inline_frame`, assumed (pruning.md, part 3): `Write` has no body, so
// `Caller` assumes its `ensures`. The plugin inlines `frame` and the checker judges the `forall`
// over `Obj` where it is used, an assumption, which the witness rule rejects as before.
// strata verify: [other] pass.
datatype Tag { T1(), T2() };
datatype Obj { MkObj(ref : int, tag : Tag) };
datatype Fld { F1(), F2() };
function frame(h : Map Obj (Map Fld int), h2 : Map Obj (Map Fld int), self : Obj) : bool {
  forall o : Obj :: forall f : Fld :: (if !(o == self) then h[o][f] == h2[o][f] else true)
}

procedure Write(h : Map Obj (Map Fld int), self : Obj, out h2 : Map Obj (Map Fld int))
spec { ensures [frame]: frame(h, h2, self); };

procedure Caller(h : Map Obj (Map Fld int), a : Obj, b : Obj)
spec { requires [a_not_b]: !(a == b); }
{
  var h2 : Map Obj (Map Fld int);
  call Write(h, a, out h2);
  assert [other]: h2[b][F2] == h[b][F2];
};
