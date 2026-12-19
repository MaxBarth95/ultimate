const two: int;
axiom two == 2;
function f(x: int): int { x + 1 }
function pdiv(x: int, y: int): int { x / y }

procedure {:strata_generated} lemma$half_body_calls_pdiv_0()
{
  assert {:label "half_body_calls_pdiv_0"} (forall x$q0: int :: (two > 0));
}

function half(x: int): int { pdiv(x, two) }

procedure {:strata_generated} lemma$wf_body_calls_Int$2ESafeDiv_0()
{
  assert {:label "wf_body_calls_Int.SafeDiv_0"} (forall x$q0: int :: (forall y$q1: int :: ((y$q1 != 0) ==> (y$q1 != 0))));
}

function wf(x: int, y: int): int { x / y }
function $24__mono$23id$23bool(x: bool): bool { x }
function $24__mono$23id$23int(x: int): int { x }
function $24__mono$23first$23int(p: [bool]int): int { p[true] }

procedure P(x: int, p: [bool]int) returns (y: int)
  requires x > 0;
  ensures y == f(x);
{
  var h: int;
  var b: bool;
  var c: int;
  y := f(x);
  assert {:label "init_calls_pdiv_0"} x > 0;
  h := half(pdiv(x, x));
  b := $24__mono$23id$23bool($24__mono$23id$23int(h) >= 0);
  c := $24__mono$23first$23int(p);
  assert {:label "ite_cond_calls_Int.SafeMod_0"} (x != 0) ==> (x != 0);
  if ((x == 0) || ((y % x) == 0)) {
    assert {:label "set_y_calls_Int.SafeDiv_0"} (x - x) != 0;
    y := y / (x - x);
    y := f(x);
  }
}
