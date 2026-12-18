procedure loopSimple(n: int) returns (r: int)
  requires n >= 0;
{
  var sum: int;
  var i: int;
  var $dec1: int;
  havoc sum;
  havoc i;
  sum := 0;
  i := 0;
  while (i < n)
    invariant i <= n;
    invariant ((i * (i - 1)) / 2) == sum;
  {
    $dec1 := n - i;
    assert $dec1 >= 0;
    sum := sum + i;
    i := i + 1;
    assert (n - i) < $dec1;
  }
  assert {:label "sum_assert"} ((n * (n - 1)) / 2) == sum;
  assert {:label "neg_cond"} i == n;
  r := sum;
}
