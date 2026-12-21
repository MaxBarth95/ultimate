//#Safe
program Core;

// An axiom after a procedure holds only for the declarations after it (Strata's scope rule). The
// plugin guards it (`axiom g ==> F`) and assumes the guard in the later procedures only
// (AXIOM-SCOPE.md). Before needs only the earlier axiom; After needs both.
// strata verify: [before_early] and [after_both] pass. Same verdict.
function f(x : int) : int;
function g(x : int) : int;
axiom [early]: f(0) == 1;
procedure Before() { assert [before_early]: f(0) == 1; };
axiom [late]: g(0) == 2;
procedure After() { assert [after_both]: f(0) == 1 && g(0) == 2; };
