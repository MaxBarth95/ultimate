//#Safe
// Date: 2026-12-21
//
// Assigning a quantified formula to a Boolean variable. The transition formula
// of the assignment is $result' = (forall x :: g(x) == 0); its negation normal
// form contains both a forall and an exists. Depending on the order of the
// equality's arguments the prenex normal form starts with exists, and the ICFG
// builder threw "support for alternating quantifiers not yet implemented".

function g(x : int) returns (int);

procedure ULTIMATE.start() returns ($result : bool)
{
    $result := (forall x : int :: g(x) == 0);
    assert $result ==> g(7) == 0;
    assert g(5) != 0 ==> !$result;
}
