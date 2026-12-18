program Core;

// rec functions are rejected for now (README, Functions): a plain one, one with `requires`
// (Strata's precondElim) and a mutual block. strata verify: 13/13 pass.
rec function f (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(f(int.sub(n, 1)), 1) };
rec function g (n : int) : int
  requires int.ge(n, 0);
  decreases n
{ if n == 0 then 0 else int.add(g(int.sub(n, 1)), 2) };
rec function even (n : int) : bool
  decreases n
{ if int.le(n, 0) then true else odd(int.sub(n, 1)) }
function odd (n : int) : bool
  decreases n
{ if int.le(n, 0) then false else even(int.sub(n, 1)) };
procedure P() {
  assert [f2]: f(2) == 2;
  assert [g1]: g(1) == 2;
  assert [e2]: even(2);
};
