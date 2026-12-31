//#Safe
// Writes the even elements.
// The fact k-induction needs: k <= i || a[i] == 7, and that k - i is even

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume 0 <= i && i < n && i % 2 == 0;
    k := 0;
    while (k < n) {
        a[k] := 7;
        k := k + 2;
    }
    assert a[i] == 7;
}
