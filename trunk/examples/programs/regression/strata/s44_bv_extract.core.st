//#Safe
program Core;

// Twin of study s44: bvextract{hi}{lo}{n} has an inclusive upper bound; the exporter writes
// Boogie's exclusive x[hi+1:lo]. 0x1234 = 4660, low byte 0x34 = 52.
// strata verify: [low_byte], [high_byte], [concat] pass. Same verdict.
procedure P() {
  assert [low_byte]: bvextract{7}{0}{16}(bv{16}(4660)) == bv{8}(52);
  assert [high_byte]: bvextract{15}{15}{16}(bv{16}(4660)) == bv{1}(0);
  assert [concat]: bvconcat{8}{8}(bv{8}(18), bv{8}(52)) == bv{16}(4660);
};
