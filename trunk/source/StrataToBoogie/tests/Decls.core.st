program Core;

// Top-level declarations: an abstract type, constants with and without a value, functions
// without a body, axioms, distinct and lemmas, all before the first procedure.

type T;
const t1 : T;
const t2 : T;
const k : int := int.add(2, 3);
const flag : bool;
const flag2 : int;
function f(x : int) : int;
function g(a : T, b : int) : bool;
axiom [f_pos]: forall x : int :: int.gt(f(x), 0);
axiom [ax_params] (y : int): f(y) == f(int.add(y, 0));
distinct [ts]: [t1, t2];
const k3 : int;
distinct [ints]: [k, flag2, k3];

lemma [f_nonneg]: forall x : int :: int.ge(f(x), 0);
lemma [lem_params] (a : T): g(a, k) ==> g(a, 5);

procedure P(x : T, out y : int)
spec {
  ensures [y_pos]: int.gt(y, 0);
}
{
  var k2 : int := k;
  y := f(k2);
  assert [ts_differ]: t1 != t2;
  assert [k_5]: k == 5;
  if (g(x, y) && flag) { y := 1; }
};
