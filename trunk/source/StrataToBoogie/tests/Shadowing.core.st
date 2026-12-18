program Core;

// A parameter or local with the name of a constant gets a fresh Boogie name.
const c : int := 1;
function h(c : int) : int;
procedure P(c : int, out r : int) { var c2 : int := c; r := c2; };
procedure Q(out r : int) { var c : bool := true; r := 1; };
