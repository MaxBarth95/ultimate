//#Unsafe
// Like StepTwo.bpl, but only writes the even elements.
// The fact k-induction needs: none

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume 0 <= i && i < n;
    k := 0;
    while (k < n) {
        a[k] := 7;
        k := k + 2;
    }
    assert a[i] == 7;
}
