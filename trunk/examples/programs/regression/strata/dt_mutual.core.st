//#Safe
program Core;

// Mutually recursive datatypes (a rose tree): selectors across the block, equality.
// strata verify: all 7 goals pass. Same verdict.
datatype Forest { FNil(), FCons(head : RoseTree, tail : Forest) }
datatype RoseTree { Node(val : int, children : Forest) };

procedure P(t : RoseTree) {
  var f : Forest := FCons(Node(1, FNil()), FCons(Node(2, FNil()), FNil()));
  assert [second]: RoseTree..val(Forest..head(Forest..tail(f))) == 2;
  assert [leafKids]: Forest..isFNil(RoseTree..children(Forest..head(f)));
  assert [single]: t == Node(RoseTree..val(t), RoseTree..children(t));
  assert [eq]: FCons(t, FNil()) == FCons(Node(RoseTree..val(t), RoseTree..children(t)), FNil());
};
