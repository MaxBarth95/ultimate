//#Safe
program Core;

// Identifier escaping: Boogie keywords, bit-vector type names, and characters Boogie does not allow.

procedure |goto|(x' : int, out a.b : int)
spec {
  ensures (a.b == int.add(x', 1));
}
{
  var returns : int := 1;
  var n! : int := returns;
  var |bv8| : int := 0;
  a.b := int.add(int.add(x', n!), |bv8|);
};
