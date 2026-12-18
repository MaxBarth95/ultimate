//#Unsafe
program Core;

// Twin of study s39c without the `rec` function: a successor of an arbitrary Nat may be 1.
//#Result: assertion two can be violated
// strata verify: [two] fail; 1 pass. Same verdict.
datatype Nat { Z(), S(p : Nat) };

function upTo2(n : Nat) : int
{ if Nat..isZ(n) then 0 else if Nat..isZ(Nat..p(n)) then 1 else 2 }

procedure P(n : Nat) { assert [two]: upTo2(S(n)) == 2; };
