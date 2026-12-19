//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `distinct` after the first procedure or lemma (procedure `Before`, line 9)
program Core;

// distinct is scoped like an axiom (study s30c): exit code 4 at the distinct.
const c1 : int;
const c2 : int;
procedure Before() { assert [before_distinct]: c1 != c2; };
distinct [d]: [c1, c2];
procedure After() { assert [after_distinct]: c1 != c2; };
