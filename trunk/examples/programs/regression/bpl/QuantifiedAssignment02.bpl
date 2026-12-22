//#Unsafe
// Date: 2026-12-21
//
// Unsafe twin of QuantifiedAssignment01.bpl: nothing forces g to be 0
// everywhere, so $result may be false.

function g(x : int) returns (int);

procedure ULTIMATE.start() returns ($result : bool)
{
    $result := (forall x : int :: g(x) == 0);
    assert $result;
}
