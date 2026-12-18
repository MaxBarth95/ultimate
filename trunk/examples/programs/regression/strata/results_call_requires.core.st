//#Unsafe
program Core;

// A violated precondition is reported at the call, with the clause's label and the callee.
//#Result: precondition x_pos of Step can be violated
// strata verify: [y_x] passes, the call's precondition x_pos fails. Same verdict.
procedure Step(x : int, out y : int) spec { requires [x_pos]: int.gt(x, 0); ensures [y_x]: y == x; }
{
  y := x;
};

procedure Main(n : int) spec { requires [n_ge]: int.ge(n, 0); }
{
  var r : int;
  call Step(n, out r);
};
