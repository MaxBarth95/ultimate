type T;
const t1: T;
const t2: T;
const k: int;
axiom k == (2 + 3);
const flag: bool;
const flag2: int;
function f(x: int): int;
function g(a: T, b: int): bool;
axiom {:strata_axiom} (forall x$q0: int :: (f(x$q0) > 0));
axiom {:strata_axiom} (forall y$q0: int :: (f(y$q0) == f(y$q0 + 0)));
axiom {:strata_distinct} t1 != t2;
const k3: int;
axiom {:strata_distinct} k != flag2;
axiom {:strata_distinct} k != k3;
axiom {:strata_distinct} flag2 != k3;

procedure lemma$f_nonneg()
{
  assert {:label "f_nonneg"} (forall x$q0: int :: (f(x$q0) >= 0));
}

procedure lemma$lem_params()
{
  assert {:label "lem_params"} (forall a$q0: T :: (g(a$q0, k) ==> g(a$q0, 5)));
}

procedure P(x: T) returns (y: int)
  ensures y > 0;
{
  var k2: int;
  k2 := k;
  y := f(k2);
  assert {:label "ts_differ"} t1 != t2;
  assert {:label "k_5"} k == 5;
  if (g(x, y) && flag) {
    y := 1;
  }
}
