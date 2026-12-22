//#Unsafe
//#Result: wrong
program Core;

// Unsafe twin of sol_quantified_result: nothing forces g to be 0 everywhere, so r may be false.
// strata verify: [post] passes, [wrong] unknown. Same verdict (not proved).
function g (x : int) : int;
procedure P(out $result : bool)
spec {
  ensures [post]: $result == (forall x : int :: g(x) == 0);
}
{
  $result := forall x : int :: g(x) == 0;
};
procedure Main() {
  var r : bool;
  call P(out r);
  assert [wrong]: r;
};
