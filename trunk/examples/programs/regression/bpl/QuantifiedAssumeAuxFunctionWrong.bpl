//#Unsafe
// Date: 2026-12-22
//
// SMTInterpol's Craig interpolation (AutomizerBpl-nestedInterpolants.epf, PdrAutomizerBpl.epf) on a quantified
// formula with a Boolean structure in its body. SMTInterpol's clausifier introduces an auxiliary function @AUX0 for
// the conjunction in the body, and a leaf of the proof contains it. The interpolant was correct, but SMTInterpol's
// interpolant checker (interpolant-check-mode, on in the regression tests) did not know the definition of @AUX0 and
// threw an AssertionError. Unsafe variant: with r, g(8) == 0.

function g(x : int) returns (int);

procedure main()
{
    var r : bool;
    var sk : int;

    havoc r, sk;
    assume (forall x : int :: (r && g(x) == 0) || (!r && g(sk) != 0));
    assert r ==> g(8) != 0;
}
