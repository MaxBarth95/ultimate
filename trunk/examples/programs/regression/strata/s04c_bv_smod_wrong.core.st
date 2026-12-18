//#Unsafe
program Core;

// Twin of study s04c, false claim: bv8.sMod(-7, 3) is not bvsmod's 2 (study E4).
// strata verify: [smod_is_smod] fail. Same verdict.
procedure P() {
  assert [smod_is_smod]: bv8.sMod(bv{8}(249), bv{8}(3)) == bv{8}(2);
};
