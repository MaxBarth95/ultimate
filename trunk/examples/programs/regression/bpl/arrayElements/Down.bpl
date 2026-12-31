//#Safe
// Writes the elements from the last to the first.
// The fact k-induction needs: k >= i || a[i] == 7

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume 0 <= i && i < n;
    k := n - 1;
    while (k >= 0) {
        a[k] := 7;
        k := k - 1;
    }
    assert a[i] == 7;
}
