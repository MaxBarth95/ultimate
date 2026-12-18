procedure Mix(x: int, b$in: int, d$in: int) returns (a: int, b: int, c: int, d: int)
  requires x > 0;
  requires b$in >= 0;
  ensures a == x;
  ensures b == (b$in + x);
  free ensures c == d$in;
  ensures d == (d$in - 1);
{
  var i: int;
  b := b$in;
  d := d$in;
  i := 0;
  a := x;
  c := d;
  assert {:label "b_entry"} b == b$in;
  while (i < 1)
    invariant i <= 1;
    invariant b == b$in;
  {
    i := i + 1;
  }
  b := b$in + x;
  d := d$in - 1;
}

procedure Bump(z$in: int) returns (z: int, w: int);
  ensures z == (z$in + 1);
  ensures w == z$in;

procedure Caller(n: int, g$in: int) returns (g: int)
  requires g$in >= 0;
  ensures g == ((g$in + n) + 1);
{
  var a: int;
  var c: int;
  var d: int;
  var w: int;
  g := g$in;
  havoc a;
  havoc c;
  d := 10;
  havoc w;
  assume n > 0;
  call a, g, c, d := Mix(n, g, d);
  assert {:label "a_n"} a == n;
  assert {:label "c_10"} c == 10;
  assert {:label "d_9"} d == 9;
  call g, w := Bump(g);
  assert {:label "w_g"} w == (g$in + n);
}
