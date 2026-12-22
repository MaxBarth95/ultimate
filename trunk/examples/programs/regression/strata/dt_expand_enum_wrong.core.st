//#Unsafe
program Core;

// A `forall` over an enum in a function body (pruning.md, part 2): the plugin expands it into one
// case per constructor, `int.gt(m[Red], 0) && int.gt(m[Green], 0) && int.gt(m[Blue], 0)`, instead
// of rejecting it. The body is assumed through `requires` and proved through `ensures`.
// strata verify: [red] pass, [all] unknown (a real violation: m[Green] == 1).
datatype Color { Red(), Green(), Blue() };
function allPos(m : Map Color int) : bool { forall c : Color :: int.gt(m[c], 0) }

procedure Inc(m : Map Color int, out m2 : Map Color int)
spec {
  requires [pos]: allPos(m);
  ensures [all]: allPos(m2);
}
{
  assert [red]: int.gt(m[Red], 0);
  m2 := m[Green := int.sub(m[Green], 1)];
};
