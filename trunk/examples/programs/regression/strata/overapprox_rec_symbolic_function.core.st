//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: application of `rec` function `sum` to arguments that are not ground values (literals and constructor terms
program Core;

// A symbolic application inside a function body, which Ultimate expands at each use, is
// rejected as well.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
function twice(n : int) : int { int.mul(2, sum(n)) }
procedure P() {
  assert [t2]: twice(2) == 6;
};
