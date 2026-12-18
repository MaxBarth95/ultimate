program Core;

// The caller assumes a callee's free requires before the call, so that a requires that needs
// it can be checked (study s34a). A bodyless callee is a contract-only declaration.

procedure Callee(x : int)
spec {
  free requires [fr]: int.gt(x, 0);
  requires [q]: int.gt(x, int.neg(1));
}
{ };

procedure NoBody(x : int, inout y : int)
spec {
  free requires [fr2]: int.gt(int.add(x, y), 0);
  requires [q2]: int.ge(int.add(x, y), 0);
  ensures [y_up]: int.gt(y, old y);
};

procedure Caller(a : int)
{
  var v : int := 1;
  call Callee(a);
  assert [after_call]: int.gt(a, 0);
  call NoBody(int.mul(a, 2), inout v);
  assert [v_up]: int.gt(v, 1);
};
