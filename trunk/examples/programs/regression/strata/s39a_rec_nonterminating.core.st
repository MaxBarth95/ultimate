//#Unsafe
program Core;

// Twin of study s39a over int: a `rec` function that does not terminate, and is not applied.
// Its termination lemma fails (study S5).
//#Result: lemma bad_terminates_
// strata verify: [bad_terminates_0], [bad_terminates_1] fail, [x_x] passes. Same verdict.
rec function bad (n : int) : int
  decreases n
{ int.add(bad(n), 1) };
procedure R(x : int) { assert [x_x]: x == x; };
