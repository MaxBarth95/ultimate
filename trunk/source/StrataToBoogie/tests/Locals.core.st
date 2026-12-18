program Core;

// Locals: each declaration without a value gets a fresh value where it is (havoc), also in every
// loop iteration (study s31a, s31b). Sibling blocks may declare the same name (s36a).

procedure InLoop()
{
  var i : int := 0;
  while (int.lt(i, 3))
    invariant int.ge(i, 0)
  {
    var x : int;
    if (int.gt(i, 0)) { assert [keeps_value]: x == 5; }
    x := 5;
    i := int.add(i, 1);
  }
};

procedure Fresh(c : bool)
{
  var x : int;
  assert [fresh_is_zero]: x == 0;
  if (c) { var y : int; assert [fresh_in_branch]: y == 0; }
};

procedure SiblingLocals(c : bool)
{
  if (c) { var x : int := 1; assert [int_x]: x == 1; }
  else { var x : bool := true; assert [bool_x]: x; }
  var a : int, b : bool;
  while (b) {
    while (int.gt(a, 0)) {
      var x : int;
      a := int.sub(a, 1);
    }
    var x : bool;
    b := x;
  }
};
