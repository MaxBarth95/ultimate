//#Unsafe
program Core;

// Twin of study s39a over int (datatypes are step 6): a rec function that does not terminate.
// Its defining axiom is guarded by its termination lemmas, so it says nothing here and cannot
// make R vacuously correct (study S5); the procedure lemma$bad_terminates_0 fails.
// strata verify: [bad_terminates_0], [bad_terminates_1], [x_zero_or_bad] fail. Same verdict.
rec function bad (n : int) : int
  decreases n
{ int.add(bad(n), 1) };
procedure R(x : int) { assert [x_zero_or_bad]: x == 0 || bad(0) == 5; };
