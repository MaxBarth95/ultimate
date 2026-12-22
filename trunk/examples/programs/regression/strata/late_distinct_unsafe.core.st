//#Unsafe
program Core;

// `distinct` is scoped like an axiom (study s30c): Before is checked without it, After with it
// (AXIOM-SCOPE.md).
//#Result: assertion before_distinct can be violated
// strata verify: [before_distinct] fails, [after_distinct] passes. Same verdict.
const c1 : int;
const c2 : int;
procedure Before() { assert [before_distinct]: c1 != c2; };
distinct [d]: [c1, c2];
procedure After() { assert [after_distinct]: c1 != c2; };
