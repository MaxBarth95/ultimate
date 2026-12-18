//#Unsafe
program Core;

// Control for s07_poly_function: a false claim about a monomorphized instance.
// strata verify: [wrong] fail. Same verdict.
function pick<T>(b : bool, x : T, y : T) : T { if b then x else y }
procedure Caller(a : int) {
  assert [wrong]: pick(int.gt(a, 0), a, int.neg(a)) == a;
};
