//#Unsafe
// The body of an inlined function may only refer to its parameters and to
// global constants. The FunctionInliner must not apply the renamings of the
// caller to it: here, the global constant c in the body of f must not become
// the argument of g (whose parameter is also named c).
// g(5) = f(6) = 6 > c = 6 > 10, which is false.
// Date: 2026-12-20

const c: int;
axiom c == 10;

function f(x: int): bool { x > c }

function g(c: int): bool { f(c + 1) }

procedure main()
{
  assert g(5);
}
