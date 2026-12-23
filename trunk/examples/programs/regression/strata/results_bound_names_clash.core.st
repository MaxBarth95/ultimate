//#Unsafe
program Core;

// Two bound variables with the same Strata name: both keep their Boogie names x$q0 and x$q1 in the
// trace, since dropping the suffixes would show `forall x :: forall x :: ...`, where the reader cannot
// tell which binder each x refers to.
//#Result: assertion goal can be violated
//#Result: x$q0
//#Result: x$q1
// strata verify: [goal] unknown. The violation is real: h(x, y) := x == y with n != 1.
function h (x : int, y : int) : bool;

procedure Main(n : int)
{
  assume [clash]: forall x : int :: (forall x : int :: h(x, x));
  assert [goal]: h(n, 1);
};
