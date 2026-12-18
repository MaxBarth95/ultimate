//#Safe
program Core;

// Twin of study s39d: a rec function with an int measure.
// strata verify: [f_terminates_0], [f_terminates_1], [f1_concrete] pass, [f1_symbolic] fail.
// Differs: Strata leaves a function with an int measure uninterpreted in SMT and unfolds only
// concrete calls; the exporter writes a defining axiom, which the solver instantiates.
rec function f (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else f(int.sub(n, 1)) };
procedure Concrete() { assert [f1_concrete]: f(1) == 0; };
procedure Symbolic(n : int) { assume [n1]: n == 1; assert [f1_symbolic]: f(n) == 0; };
