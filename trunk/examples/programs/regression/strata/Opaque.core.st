//#Safe
program Core;

// An opaque procedure whose contract is enough for its caller, and whose body meets the
// contract. The exporter writes the contract-only Half for callers and Half$body, which is
// verified on its own.
// strata verify: [y_twice], [$__callElimAssert_x_even_2] and [r_n] pass. Same verdict.
procedure Half(x : int, out y : int)
spec {
  requires [x_even]: int.mod(x, 2) == 0;
  ensures [y_twice]: int.add(y, y) == x;
}
opaque
{
  y := int.div(x, 2);
};

procedure Caller(n : int, out r : int)
{
  call Half(int.mul(n, 2), out r);
  assert [r_n]: r == n;
};
