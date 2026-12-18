//#Safe
program Core;

// From Strata's tests: StrataTest/Languages/Core/Examples/DatatypeTree.lean, Test 7
// (treeDestructorPgm), unchanged.
// strata verify: all 11 goals pass. Same verdict.

datatype Tree () { Leaf(val: int), Node(left: Tree, right: Tree) };

procedure TestTreeDestructor()
spec {
  ensures true;
}
{
  var t : Tree;
  var v : int;
  var l : Tree;
  var r : Tree;

  // Create a Leaf value with known content
  t := Leaf(42);

  // Extract the val using the destructor function
  v := Tree..val(t);

  // Assert the extracted val is correct
  assert [valIs42]: v == 42;

  // Create a Node with known children
  t := Node(Leaf(10), Leaf(20));

  // Extract the left child
  l := Tree..left(t);

  // Assert the left child is a Leaf with val 10
  assert [leftIsLeaf]: Tree..isLeaf(l);
  assert [leftVal]: Tree..val(l) == 10;

  // Extract the right child
  r := Tree..right(t);

  // Assert the right child is a Leaf with val 20
  assert [rightIsLeaf]: Tree..isLeaf(r);
  assert [rightVal]: Tree..val(r) == 20;
};
