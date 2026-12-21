//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: axiom after the first procedure or lemma (check `wf_body_calls_Int.SafeDiv_0` that Strata generates, line 8
program Core;

// An axiom after a check that Strata generates (here a well-formedness lemma of wf) is rejected:
// the check, a lemma, is in Strata's scope rule too (the exporter writes it; the plugin rejects it).
function wf(x : int, y : int) : int requires y != 0; { int.safeDiv(x, y) }
axiom [a]: wf(4, 2) == 2;
// `P` uses `wf`, so the axiom is reached (pruning.md).
procedure P() { assert [q]: wf(4, 2) == 2; };
