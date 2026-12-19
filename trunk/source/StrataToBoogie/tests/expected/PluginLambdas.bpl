type {:strata_type "arrow"} arrow $a0 $a1;
function {:strata_apply} $apply<a, b>($f: arrow a b, $x: a): b;
function {:strata_lambda} $lambda1($v0: int): arrow int int;
axiom {:strata_lambda_def "$lambda1"} (forall $v0: int, $x$z: int :: $apply($lambda1($v0), $x$z) == ($x$z + $v0));
function {:strata_lambda} $lambda2(): arrow int int;
axiom {:strata_lambda_def "$lambda2"} (forall $x: int :: $apply($lambda2(), $x) == (add1($x)));
function {:strata_lambda} $lambda3($c0: int): arrow int int;
axiom {:strata_lambda_def "$lambda3"} (forall $c0: int, $x$z: int :: $apply($lambda3($c0), $x$z) == ($x$z * $c0));

function add1(x: int): int { x + 1 }
function applyTwice(f: arrow int int, x: int): int { $apply(f, $apply(f, x)) }

procedure P(y: int)
{
  var g: arrow int int;
  g := $lambda1(y);
  assert {:label "a"} $apply(g, 1) == (1 + y);
  assert {:label "b"} applyTwice($lambda2(), 3) == 5;
  assert {:label "c"} (forall k$q0: int :: ($apply($lambda3(k$q0), 2) == (k$q0 + k$q0)));
}
