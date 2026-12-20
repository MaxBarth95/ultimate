//#Safe
// The body of an inlined function may only refer to its parameters and to
// global constants. The FunctionInliner must not apply the renamings of the
// caller to it: here, the global constant c in the body of f must neither
// become the argument of g (whose parameter is also named c) nor the renamed
// bound variable of the quantifier (which is named c as well).
// Date: 2026-12-20

const c: int;
axiom c == 10;

function f(x: int): bool { x > c }

function g(c: int): bool { f(c + 1) }

procedure main()
{
  assert !g(5);
  assert (forall c: int :: c > 10 ==> f(c));
}
