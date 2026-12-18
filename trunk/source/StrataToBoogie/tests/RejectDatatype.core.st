program Core;

// Twin of study s39c: datatypes belong to step 6 and are rejected (exit 4).
datatype Nat { Z(), S(p : Nat) };
rec function toInt (@[cases] n : Nat) : int
{ if Nat..isZ(n) then 0 else int.add(toInt(Nat..p(n)), 1) };
procedure P() { assert [two]: toInt(S(S(Z()))) == 2; };
