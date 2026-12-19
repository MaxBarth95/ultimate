//#Safe
program Core;

// Twin of study s39c with the `rec` function: structural recursion over Nat, applied to ground
// terms only. The exporter computes `toInt(S(S(Z())))` with Strata's evaluator and states it
// as an axiom; `toInt` itself stays uninterpreted (no defining axiom, PLAN.md step 8). The
// termination lemma speaks about `Nat$size`, Strata's `Nat..adtRank`.
// strata verify: [toInt_terminates_0], [two], [three] pass. Same verdict.
datatype Nat { Z(), S(p : Nat) };

rec function toInt (@[cases] n : Nat) : int
{ if Nat..isZ(n) then 0 else int.add(1, toInt(Nat..p!(n))) };

procedure P() { assert [two]: toInt(S(S(Z()))) == 2; };
procedure Q() { assert [three]: toInt(S(S(S(Z())))) == int.add(toInt(S(Z())), 2); };
