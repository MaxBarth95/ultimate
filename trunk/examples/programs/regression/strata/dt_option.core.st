//#Safe
program Core;

// Option: selector, injectivity, a value built from its fields.
// strata verify: all 9 goals pass. Same verdict.
datatype Option { None(), Some(val : int) };

function getOr(o : Option, d : int) : int { if Option..isSome(o) then Option..val(o) else d }

procedure P(x : int, y : int, o : Option, p : Option) {
  var s : Option := Some(5);
  assert [val5]: Option..isSome(s) && Option..val(s) == 5;
  assert [notNone]: s != None();
  assert [inj]: Some(x) == Some(y) ==> x == y;
  assert [getOr]: getOr(Some(x), 0) == x && getOr(None(), y) == y;
  assume [both]: Option..isSome(o) && Option..isSome(p) && Option..val(o) == Option..val(p);
  assert [same]: o == p;
};
