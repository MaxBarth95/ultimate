program Core;
// A constant whose value is a lambda, fixed by an axiom.
const inc : int -> int;
axiom [def]: inc == (fun x : int => int.add(x, 1));
procedure P() {
  assert [ok]: inc(1) == 2;
};
