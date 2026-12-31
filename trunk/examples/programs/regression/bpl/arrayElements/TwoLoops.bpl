//#Safe
// Two loops, one after the other. The second must not lose what the first wrote.
// The fact k-induction needs: k <= i || a[i] == 7 in the first loop, a[i] == 7 and k <= i || b[i] == 7 in the second

var a, b : [int]int;

procedure main() returns ()
modifies a, b;
{
    var i, k, n : int;
    assume 0 <= i && i < n;
    k := 0;
    while (k < n) {
        a[k] := 7;
        k := k + 1;
    }
    k := 0;
    while (k < n) {
        b[k] := a[k];
        k := k + 1;
    }
    assert b[i] == 7;
}
