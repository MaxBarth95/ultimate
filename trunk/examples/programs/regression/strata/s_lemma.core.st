//#Unsafe
program Core;

// Twin of study s_lemma: a lemma is proved and never assumed. The exporter writes a procedure
// lemma$bad_lemma that asserts it; no axiom.
// strata verify: [bad_lemma] fail, [after_lemma] fail. Same verdict.
lemma [bad_lemma]: false;
procedure After(x : int) { assert [after_lemma]: x == 0; };
