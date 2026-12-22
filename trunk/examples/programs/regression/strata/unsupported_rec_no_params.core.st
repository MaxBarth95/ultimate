//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `rec` function `c` without parameters
program Core;

// A `rec` function without parameters.
rec function c () : int
  decreases 0
{ int.add(c(), 1) };
// `P` applies `c`, so it is reached (pruning.md); otherwise only `c`'s termination lemma would be
// checked, and fail, as in Strata.
procedure P() { assert [one]: c() == c(); };
