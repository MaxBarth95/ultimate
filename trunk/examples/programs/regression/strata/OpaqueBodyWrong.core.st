//#Unsafe
program Core;

// The body of an opaque procedure is still verified against its contract (as Abs$body), even
// with no caller.
// strata verify: [r_pos] fail. Same verdict.
procedure Abs(x : int, out r : int)
spec {
  ensures [r_pos]: int.gt(r, 0);
}
opaque
{
  r := if int.lt(x, 0) then int.neg(x) else x;
};
