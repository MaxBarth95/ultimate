//#Unsafe
// Date: 2026-12-22
//
// Two error locations. The shortest counterexample reaches the first one through
// a call of a function marked {:overapproximation}; it may not be an execution of
// the program, so it is no violation, and the analysis has to go on, also with
// "Stop after first violation was found" (the default). The second error location
// is violated by a real counterexample (c <= 0), so the program is unsafe.
// Before, the analysis stopped at the first counterexample and said UNKNOWN.

function { :overapproximation "bitwiseAnd" } ~bitwiseAnd(in0 : int, in1 : int) returns (out : int);

procedure main() returns (#res : int)
{
    var x : int;
    var c : int;
    var d : int;

    havoc c;
    if (c > 0) {
        x := ~bitwiseAnd(1, 2);
        assert x == 0;
    } else {
        d := c;
        d := d - 1;
        d := d + 1;
        assert d > 5;
    }
}
