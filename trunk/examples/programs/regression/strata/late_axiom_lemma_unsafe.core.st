//#Unsafe
program Core;

// A lemma before an axiom is proved without it; a lemma after it, with it (AXIOM-SCOPE.md).
//#Result: lemma l_before can be violated
// strata verify: [l_before] fails, [l_after] passes. Same verdict.
const c : int;
lemma [l_before]: c == 1;
axiom [ax]: c == 1;
lemma [l_after]: c == 1;
