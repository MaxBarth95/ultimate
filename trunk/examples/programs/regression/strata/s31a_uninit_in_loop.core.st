//#Unsafe
program Core;

// Twin of study s31a: a var without a value inside a loop body has a fresh value in every
// iteration. The exporter hoists it and writes `havoc x` where it is declared.
// strata verify: [keeps_value] unknown, since the loop is cut at its invariant.
// Differs: executing the loop reaches iteration 2 with an arbitrary x.
procedure P() {
  var i : int := 0;
  while (int.lt(i, 3))
    invariant int.ge(i, 0)
  {
    var x : int;
    if (int.gt(i, 0)) { assert [keeps_value]: x == 5; }
    x := 5;
    i := int.add(i, 1);
  }
};
