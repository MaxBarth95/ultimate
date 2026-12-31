//#Safe
// Writes a constant to every element.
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
        k := k + 1;
    }
    assert a[i] == 7;
}
