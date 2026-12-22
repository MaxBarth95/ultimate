//#Safe
// Date: 2026-12-21
//
// A {:const_array} function used in an axiom. The ICFG builder defines such a
// function with SMT's const, but did not register it as a program function, so
// the axioms failed with "No corresponding IProgramFunction for (constIntArray
// Int (Array Int Int))".

function { :const_array } constIntArray(value : int) returns ([int]int);

const zeros : [int]int;
axiom zeros == constIntArray(0);

const nested : [int][int]bool;
axiom nested == constBoolArray2(constBoolArray(false))[3 := constBoolArray(true)];

function { :const_array } constBoolArray(value : bool) returns ([int]bool);
function { :const_array } constBoolArray2(value : [int]bool) returns ([int][int]bool);

procedure ULTIMATE.start(i : int, j : int)
{
    assert zeros[i] == 0;
    assert nested[3][j];
    assert i != 3 ==> !nested[i][j];
}
