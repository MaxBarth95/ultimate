procedure Test(g$in: bool, x: bool) returns (g: bool, y: bool)
  ensures y == x;
  ensures y != x;
{
  g := g$in;
  y := x || x;
}
