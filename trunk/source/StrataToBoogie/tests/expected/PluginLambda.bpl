type {:strata_type "arrow"} arrow $a0 $a1;
function {:strata_apply} $apply<a, b>($f: arrow a b, $x: a): b;
function {:strata_lambda} $lambda1(): arrow int int;
axiom {:strata_lambda_def "$lambda1"} (forall $x$y: int :: $apply($lambda1(), $x$y) == ($x$y + 1));

function twice(f: arrow int int, x: int): int { $apply(f, $apply(f, x)) }

procedure P(x: int)
{
  assert {:label "l"} twice($lambda1(), x) == (x + 2);
}
