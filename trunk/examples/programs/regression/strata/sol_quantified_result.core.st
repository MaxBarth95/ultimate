//#Safe
program Core;

// A quantified formula assigned to a Boolean output, the form of Strata-Solidity's
// `<f>$post<i>` procedures. In Ultimate the assignment's transition formula
// $result' == (forall x :: g(x) == 0) has an exists and a forall after negation normal form;
// when the prenex normal form starts with the exists (which depends on the order of the
// equality's arguments, here with the assignment alone in P), the ICFG builder used to stop
// with "support for alternating quantifiers not yet implemented".
// strata verify: [post], [instance], [counterexample] pass. Same verdict.
function g (x : int) : int;
procedure P(out $result : bool)
spec {
  ensures [post]: $result == (forall x : int :: g(x) == 0);
}
{
  $result := forall x : int :: g(x) == 0;
};
procedure Main() {
  var r : bool;
  call P(out r);
  assert [instance]: r ==> g(7) == 0;
  assert [counterexample]: g(5) != 0 ==> !(r);
};
