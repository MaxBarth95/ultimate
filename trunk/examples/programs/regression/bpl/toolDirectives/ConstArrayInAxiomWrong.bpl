//#Unsafe
// Date: 2026-12-21
//
// Unsafe twin of ConstArrayInAxiom.bpl: the axiom fixes every cell of zeros
// to 0, so zeros[i] == 1 fails.

function { :const_array } constIntArray(value : int) returns ([int]int);

const zeros : [int]int;
axiom zeros == constIntArray(0);

procedure ULTIMATE.start(i : int)
{
    assert zeros[i] == 1;
}
