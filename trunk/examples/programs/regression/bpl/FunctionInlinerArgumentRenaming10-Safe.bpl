//#Safe
// A quantifier in the body of an inlined function that binds a variable named
// like a parameter shadows that parameter, so the FunctionInliner must not
// replace the bound variable by the argument.
// f(0) = (exists x: int :: x > 10), which is true.
// Date: 2026-12-20

function f(x: int): bool { (exists x: int :: x > 10) }

procedure main()
{
  assert f(0);
}
