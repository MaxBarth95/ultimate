//#Safe
program Core;

// Twin of study s30b with the contradictory axiom first, the form the exporter accepts: every
// procedure after it is vacuously correct.
// strata verify: [before] and [after] pass. Same verdict.
axiom [bad]: false;
procedure Before(x : int) { assert [before]: x == 0; };
procedure After(x : int) { assert [after]: x == 0; };
