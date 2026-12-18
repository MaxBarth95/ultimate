//#Safe
program Core;

// Twin of study s07 without its polymorphic procedure, which the exporter rejects (golden test
// RejectPolyProc). The polymorphic function is monomorphized by Strata's own pass (study C1).
// strata verify: [r5], [rb] pass. Same verdict.
function id<T>(x : T) : T { x }
function pick<T>(b : bool, x : T, y : T) : T { if b then x else y }
procedure Caller() {
  var r : int := id(5);
  assert [r5]: r == 5;
  var b : bool := pick(true, id(false), true);
  assert [rb]: !b;
};
