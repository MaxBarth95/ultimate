program Core;

// An axiom after a lemma would make the lemma provable in Boogie only: exit code 4.
const c : int;
lemma [l]: c == 1;
axiom [ax]: c == 1;
