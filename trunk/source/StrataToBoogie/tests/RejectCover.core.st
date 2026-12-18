program Core;

// `cover` is not translated (plan, rule S7): exit code 4 at the statement.
procedure P(x : int, out y : int)
{
  y := x;
  cover [reach]: int.gt(y, 0);
};
