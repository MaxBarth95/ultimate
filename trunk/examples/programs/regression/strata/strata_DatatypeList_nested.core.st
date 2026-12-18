//#Safe
program Core;

// From Strata's tests: StrataTest/Languages/Core/Examples/DatatypeList.lean, Test 8
// (listNestedPgm), unchanged.
// strata verify: all 4 goals pass. Same verdict.
datatype List () { Nil(), Cons(head: int, tail: List) };

procedure TestListNested()
spec {
  ensures true;
}
{
  var xs : List;
  var second : int;

  // Create a list with two elements: [1, 2]
  xs := Cons(1, Cons(2, Nil()));

  // Get the second element (head of tail)
  second := List..head(List..tail(xs));

  // Assert the second element is 2
  assert [secondIs2]: second == 2;
};
