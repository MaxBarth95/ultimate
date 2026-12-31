//#Safe
// The loop changes the index of the element in the assertion, so no fact about a fixed element is proposed.
// The fact k-induction needs: k == 0 || a[i] == 7

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n : int;
    assume n > 0;
    k := 0;
    while (k < n) {
        a[k] := 7;
        i := k;
        k := k + 1;
    }
    assert a[i] == 7;
}
