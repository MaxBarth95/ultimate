//#Unsafe
program Core;

// Control for s44: bits 7..0 of 0x1234 are 0x34, not 0x12.
// strata verify: [wrong_byte] fail. Same verdict.
procedure P() {
  assert [wrong_byte]: bvextract{7}{0}{16}(bv{16}(4660)) == bv{8}(18);
};
