//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: axiom after the first procedure or lemma (lemma `l`, line 8)
program Core;

// An axiom after a lemma would make the lemma provable in Boogie only: exit code 4.
const c : int;
lemma [l]: c == 1;
axiom [ax]: c == 1;
