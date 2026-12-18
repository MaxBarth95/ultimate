//#Safe
program Core;

// Twin of study s39e: the contradictory equation written by hand as an axiom. The exporter
// keeps a user's axiom as it is, so every procedure is vacuously correct, as in Strata.
// strata verify: [x_zero_after_axiom], [x_zero_or_bad] pass. Same verdict.
function bad(n : int) : int;
axiom [bad_eq]: forall n : int :: bad(n) == int.add(bad(n), 1);
procedure P(x : int) { assert [x_zero_after_axiom]: x == 0; };
procedure Q(x : int) { assert [x_zero_or_bad]: x == 0 || bad(0) == 5; };
