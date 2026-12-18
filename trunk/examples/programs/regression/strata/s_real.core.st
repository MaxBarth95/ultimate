//#Safe
program Core;

// Real arithmetic: literals (decimals and frac), operators, division.
// strata verify: [quarter], [third], [ordered], [neg] pass. Same verdict.
procedure P(r : real) {
  var q : real := real.div(1.0, 4.0);
  assert [quarter]: q == 0.25;
  assert [third]: real.mul(frac{1, 3}, 3.0) == 1.0;
  assert [ordered]: real.lt(r, real.add(r, 0.5));
  assert [neg]: real.neg(real.sub(r, 1.5)) == real.sub(1.5, r);
};
