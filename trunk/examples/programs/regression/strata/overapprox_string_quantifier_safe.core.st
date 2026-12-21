//#Safe
program Core;

// A quantifier over strings in an axiom: the uninterpreted sort could have finitely many elements,
// Strata's strings do not, so every counterexample becomes unknown (program-wide flag). A proof
// that uses the axiom stays sound.
// strata verify: [f_a] passes. Same verdict.
function f(s : string) : int;
axiom [nonneg]: forall s : string :: int.ge(f(s), 0);
procedure P() {
  assert [f_a]: int.ge(f("a"), 0);
};
