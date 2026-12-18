//#Safe
program Core;

// Twin of study s37a: map extensionality.
// strata verify: [ext], [upd_same] unknown; both pass with --use-array-theory.
// Differs by design: Ultimate's maps are extensional, Strata's only with --use-array-theory
// (PLAN.md, known semantic difference).
procedure Pointwise(a : Map int int, b : Map int int) {
  assume [same]: forall i : int :: a[i] == b[i];
  assert [ext]: a == b;
};
procedure Update(a : Map int int, i : int) {
  assert [upd_same]: a[i := a[i]] == a;
};
