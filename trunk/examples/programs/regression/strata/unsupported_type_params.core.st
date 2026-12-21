//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: type `U` with parameters
program Core;

// A type with parameters becomes `type U a;`; the plugin rejects it.
type U (a : Type);
// `P` has a check and uses `U`, so `U` is reached (pruning.md).
procedure P(x : U int) { assert [t]: x == x; };
