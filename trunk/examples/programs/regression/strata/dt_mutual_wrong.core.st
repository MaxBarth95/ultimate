//#Unsafe
program Core;

// Mutually recursive datatypes: the children of an arbitrary node may be a non-empty forest.
//#Result: assertion leaf can be violated
// strata verify: [leaf] fails. Same verdict.
datatype Forest { FNil(), FCons(head : RoseTree, tail : Forest) }
datatype RoseTree { Node(val : int, children : Forest) };

procedure P(t : RoseTree) {
  assume [pos]: int.gt(RoseTree..val(t), 0);
  assert [leaf]: Forest..isFNil(RoseTree..children(t));
};
