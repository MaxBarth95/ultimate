program Core;

// Quantifiers: triggers on uninterpreted functions and map selects are kept; a trigger on a
// function with a body (which Ultimate expands) is dropped.
function h(x : int) : int;
function sq(x : int) : int { int.mul(x, x) }
axiom [h_pos]: forall i : int :: { h(i) } int.gt(h(i), 0);
axiom [h_two] (i : int, j : int) { h(i), h(j) } { h(i) }: h(i) == h(j) ==> i == j || true;
procedure P(m : Map int int) {
  assume [m_pos]: forall i : int :: { m[i] } int.gt(m[i], 0);
  assert [sq]: forall i : int :: { sq(i) } int.ge(sq(i), 0);
  assert [ex]: exists i : int, j : bool :: j ==> int.gt(m[i], 0);
};
