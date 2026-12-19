//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `rec` function `c` without parameters
program Core;

// A `rec` function without parameters.
rec function c () : int
  decreases 0
{ int.add(c(), 1) };
procedure P() { assert [one]: 1 == 1; };
