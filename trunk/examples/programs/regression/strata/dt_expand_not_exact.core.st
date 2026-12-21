//#Unsupported
//#Result: unsupported: `forall` over `Point` in an assumption (`assume`)
program Core;

// A quantifier over a non-recursive datatype that is not expanded (pruning.md, part 2): `f(p)`
// would become `f(MkPoint(p$x, p$y))`, a datatype term of fresh variables for which the exporter
// writes no facts, so the expansion would not be exact. The `forall` stays and the witness rule
// rejects it, since it is assumed.
// strata verify: [f_pos] pass.
datatype Point { MkPoint(x : int, y : int) };
function f(p : Point) : int;

procedure P(a : int)
{
  assume [all]: forall p : Point :: int.ge(f(p), Point..x(p));
  assert [f_pos]: int.ge(f(MkPoint(int.add(a, 1), 0)), a);
};
