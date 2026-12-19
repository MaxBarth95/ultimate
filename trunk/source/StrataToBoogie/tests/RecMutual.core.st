program Core;

// A mutual block: both functions are declared without bodies, and the ground applications
// get values that Strata's evaluator computes through the other function.
rec function even (n : int) : bool
  decreases n
{ if int.le(n, 0) then true else odd(int.sub(n, 1)) }
function odd (n : int) : bool
  decreases n
{ if int.le(n, 0) then false else even(int.sub(n, 1)) };
procedure P() {
  assert [e10]: even(10);
  assert [o7]: odd(7);
  assert [not_e3]: !even(3);
};
