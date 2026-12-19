//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: the value of `f` at ground arguments: Strata's evaluator stops at `g(0)` (an uninterpreted function, a viol
program Core;

// A ground application whose evaluation reaches an uninterpreted function has no known value:
// rejected.
function g (n : int) : int;
rec function f (n : int) : int
  decreases n
{ if int.le(n, 0) then g(n) else f(int.sub(n, 1)) };
procedure P() {
  assert [f2]: f(2) == g(0);
};
