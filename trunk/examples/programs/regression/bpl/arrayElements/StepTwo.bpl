//#Safe
// Writes two elements in each iteration.
// The fact k-induction needs: k <= i || a[i] == 7

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume 0 <= i && i < n;
    k := 0;
    while (k < n) {
        a[k] := 7;
        a[k + 1] := 7;
        k := k + 2;
    }
    assert a[i] == 7;
}
