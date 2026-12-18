//#Safe
program Core;

// A lemma that follows from an earlier axiom, with parameters: it is proved as procedure
// lemma$f_pos_at.
// strata verify: [f_pos_at] pass. Same verdict.
function f(x : int) : int;
axiom [f_pos]: forall x : int :: int.gt(f(x), 0);
lemma [f_pos_at] (a : int): int.ge(f(int.add(a, 1)), 1);
