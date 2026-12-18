//#Safe
program Core;

// Quantifiers with triggers: kept on uninterpreted functions and map selects.
// strata verify: [inst], [pos], [ex] pass. Same verdict.
function h(x : int) : int;
axiom [h_pos]: forall i : int :: { h(i) } int.gt(h(i), 0);
procedure P(m : Map int int, a : int) {
  assume [m_pos]: forall i : int :: { m[i] } int.gt(m[i], 0);
  assert [inst]: int.gt(m[a], 0);
  assert [pos]: int.gt(int.add(h(a), m[a]), 1);
  assert [ex]: exists j : int :: j == a && int.gt(h(j), 0);
};
