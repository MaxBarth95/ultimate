//#Unsafe
program Core;

// Results in Strata terms: the message names the obligation, and the counterexample uses Strata
// names. The exporter renames the input copy of inout g to g$in (old g is shown as old(g)), the
// second local t to t$v2, the local x to x$v2 (it would clash with the constant x), and the loop
// measure to $dec1; it also writes `g := g$in` and `$dec1 := ...`, which the trace leaves out.
//#Result: assertion keeps_value can be violated
//#Result: g := g + t;
//#Result: assert g == old(g) + x;
//#Result: assert 2 - i < decreases;
//#Result: old(g)=
//#NotInResult: $in
//#NotInResult: $v2
//#NotInResult: $dec
//#NotInResult: :label
// strata verify: [keeps_value] unknown (calls are replaced by contracts), the other 3 pass.
const x : int;

procedure Step(inout g : int, c : bool) spec { ensures [g_grows]: int.gt(g, old g); }
{
  if (c) { var t : int := g; g := int.add(t, 1); }
  else { var t : int := 2; g := int.add(g, t); }
};

procedure Main(inout g : int, n : int) spec { requires [n_pos]: int.gt(n, 0); }
{
  var x : int := n;
  var i : int := 0;
  while (int.lt(i, 2)) decreases int.sub(2, i) invariant [i_le]: int.le(i, 2) {
    call Step(inout g, i == 0);
    i := int.add(i, 1);
  }
  assert [keeps_value]: g == int.add(old g, x);
};
