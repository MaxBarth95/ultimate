//#Safe
program Core;

// Twin of study s39c without the `rec` function (written before step 8, when `rec` functions were
// rejected; `s39c_rec_ground` has the `rec` version): the Nat datatype with a function that looks two
// constructors deep.
// strata verify: all 4 goals pass. Same verdict.
datatype Nat { Z(), S(p : Nat) };

function upTo2(n : Nat) : int
{ if Nat..isZ(n) then 0 else if Nat..isZ(Nat..p(n)) then 1 else 2 }

procedure P() { assert [two]: upTo2(S(S(Z()))) == 2; };
procedure Q(n : Nat) { assert [nonneg]: int.ge(upTo2(n), 0); };
procedure R(n : Nat) { assume [succ]: Nat..isS(n); assert [pos]: int.gt(upTo2(n), 0); };
