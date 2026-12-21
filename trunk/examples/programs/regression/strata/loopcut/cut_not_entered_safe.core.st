//#Safe
program Core;

// As Solidity's ControlFlow.scanWithBreak: the invariant says nothing about `found` when the loop is not entered;
// the postcondition needs that a loop that is not entered leaves `found` unchanged. The cut keeps the state on that
// path (as Strata's loop elimination does) and havocs only when the loop is entered.
// strata verify: all pass.
procedure Scan(n : int, out found : bool)
spec {
  requires int.ge(n, 0);
  ensures [none_if_empty]: if n == 0 then found == false else true;
}
{
  var i : int := 0;
  found := false;
  search: {
    while (int.lt(i, n))
      invariant [few]: if found == false then int.le(i, 3) else true
    {
      if (i == 3) {
        found := true;
        exit search;
      }
      i := int.add(i, 1);
    }
  }
};
