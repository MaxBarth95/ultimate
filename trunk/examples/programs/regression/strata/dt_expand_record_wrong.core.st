//#Unsafe
program Core;

// Quantifiers over a record, a datatype with one constructor (pruning.md, part 2): `forall p :
// Point` becomes `forall p$x, p$y : int`, and `Point..x(MkPoint(p$x, p$y))` becomes `p$x`, so no
// datatype term is left that would need the exporter's facts. `p == q` becomes
// `Point..isMkPoint(q) && Point..x(q) == p$x && Point..y(q) == p$y`. Before, the `forall` in the
// assumption and the `exists` in the assertions were rejected (witness rule).
// strata verify: [g_pos] unknown (a real violation: g(a + 1) == 0), [ex], [eq] pass.
datatype Point { MkPoint(x : int, y : int) };
function g(v : int) : int;

procedure P(a : int, q : Point)
{
  assume [all]: forall p : Point :: Point..x(p) == Point..y(p) ==> int.ge(g(Point..x(p)), 0);
  assert [g_pos]: int.ge(g(int.add(a, 1)), 1);
  assert [ex]: exists p : Point :: Point..x(p) == a && int.gt(Point..y(p), a);
  assert [eq]: exists p : Point :: p == q && Point..x(p) == Point..x(q);
};
