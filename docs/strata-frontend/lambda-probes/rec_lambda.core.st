program Core;
// A lambda in the body of a rec function that is never applied: the rec definition is dropped, and with it the lambda.
rec function bad (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else (fun x : int => x)(bad(int.sub(n, 1))) };
procedure P() {
  assert [ok]: true;
};
