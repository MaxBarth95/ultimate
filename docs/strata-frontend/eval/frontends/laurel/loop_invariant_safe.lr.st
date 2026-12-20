procedure count(n: int) returns (r: int)
  requires n >= 0
  opaque
  ensures r == n
{
    var i: int := 0;
    while (i < n)
      invariant 0 <= i && i <= n
    {
        i := i + 1
    };
    r := i
};
