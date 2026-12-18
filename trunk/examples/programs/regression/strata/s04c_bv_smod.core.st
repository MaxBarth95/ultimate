//#Safe
program Core;

// Twin of study s04c, true claim only: bv8.sMod is SMT-LIB's bvsrem (study E4). -7 = 249, 3:
// bvsrem gives -1 (255), bvsmod would give 2. The exporter writes {:builtin "bvsrem"}.
// strata verify: [smod_is_srem] pass. Same verdict.
procedure P() {
  assert [smod_is_srem]: bv8.sMod(bv{8}(249), bv{8}(3)) == bv{8}(255);
};
