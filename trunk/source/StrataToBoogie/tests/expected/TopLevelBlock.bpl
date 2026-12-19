procedure {:strata_block} $block1()
{
  var c: int;
  var y: int;
  c := 2;
  y := 5;
  assert {:label "sum"} (c + y) == 7;
  assert {:label "wrong"} c == 3;
}

procedure P(x: int) returns (r: int)
  ensures r == (x + 1);
{
  r := x + 1;
}
