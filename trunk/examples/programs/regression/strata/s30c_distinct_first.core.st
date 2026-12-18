//#Safe
program Core;

// Twin of study s30c with `distinct` before both procedures, the form the exporter accepts.
// The exporter writes `axiom c1 != c2;`.
// strata verify: [before_distinct] and [after_distinct] pass. Same verdict.
const c1 : int;
const c2 : int;
distinct [d]: [c1, c2];
procedure Before() { assert [before_distinct]: c1 != c2; };
procedure After() { assert [after_distinct]: c1 != c2; };
