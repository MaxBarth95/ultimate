//#Unsafe
// Like Constant.bpl, but does not write the last element.
// The fact k-induction needs: none

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume 0 <= i && i < n;
    k := 0;
    while (k < n - 1) {
        a[k] := 7;
        k := k + 1;
    }
    assert a[i] == 7;
}
