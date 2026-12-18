//#Safe
program Core;

// Twin of study s39c over int: a terminating rec function gives a usable definition.
// strata verify: [sum_terminates_0], [sum_terminates_1], [three] pass. Same verdict.
rec function sum (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sum(int.sub(n, 1))) };
procedure P() { assert [three]: sum(2) == 3; };
