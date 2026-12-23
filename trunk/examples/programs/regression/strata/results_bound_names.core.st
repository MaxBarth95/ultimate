//#Unsafe
program Core;

// Bound variables appear in traces by their Strata names. The exporter names a bound variable x$qN
// (N its de Bruijn depth); the backtranslator drops the suffix where no other identifier of the
// quantifier has the same name.
//#Result: assertion goal can be violated
//#NotInResult: $q
// strata verify: [goal] unknown. The violation is real: g(x) := x <= n meets the assumption.
function g (x : int) : bool;

procedure Main(n : int)
{
  assume [all]: forall x : int :: g(x) || int.gt(x, n);
  assert [goal]: g(int.add(n, 1));
};
