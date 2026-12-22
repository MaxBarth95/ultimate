//#Unsafe
program Core;

// Wrong twin of dt_term_exists: no `v` gives both coordinates.
//#Result: assertion ex can be violated
// strata verify: [ex] fails. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure P(a : int) {
  assert [ex]: exists v : int :: Point..x(MkPoint(v, 0)) == a && Point..y(MkPoint(v, 0)) == a;
};
