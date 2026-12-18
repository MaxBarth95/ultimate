//#Safe
program Core;

// From Strata's tests: StrataTest/Languages/Core/Examples/MutualDatatypes.lean, Test 2
// (roseTreeDestructorPgm), unchanged.
// strata verify: all 8 goals pass. Same verdict.

  datatype Forest { FNil(), FCons(head: RoseTree, tail: Forest) }
  datatype RoseTree { Node(val: int, children: Forest) };

procedure TestRoseTreeDestructor()
spec {
  ensures true;
}
{
  var t : RoseTree;
  var f : Forest;
  var v : int;
  var c : Forest;

  t := Node(42, FNil());

  v := RoseTree..val(t);
  assert [valIs42]: v == 42;

  c := RoseTree..children(t);
  assert [childrenIsNil]: Forest..isFNil(c);

  f := FCons(Node(10, FNil()), FNil());

  t := Forest..head(f);
  assert [headIsNode]: RoseTree..isNode(t);
  assert [headVal]: RoseTree..val(t) == 10;

  f := Forest..tail(f);
  assert [tailIsNil]: Forest..isFNil(f);
};
