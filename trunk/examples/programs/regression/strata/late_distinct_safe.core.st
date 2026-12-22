//#Safe
program Core;

// `distinct` is scoped like an axiom (study s30c). Before does not need it (AXIOM-SCOPE.md).
// strata verify: [before_eq] and [after_distinct] pass. Same verdict.
const c1 : int;
const c2 : int;
procedure Before() { assert [before_eq]: c1 == c1; };
distinct [d]: [c1, c2];
procedure After() { assert [after_distinct]: c1 != c2; };
