//#Unsafe
program Core;

// Option: two values with the same `val!` need not be equal (one may be None).
//#Result: assertion same can be violated
// strata verify: [same] fails. Same verdict.
datatype Option { None(), Some(val : int) };

procedure P(o : Option, p : Option) {
  assume [vals]: Option..isSome(o) && Option..val!(o) == Option..val!(p);
  assert [same]: o == p;
};
