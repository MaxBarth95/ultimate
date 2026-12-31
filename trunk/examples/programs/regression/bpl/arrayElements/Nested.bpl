//#Safe
// A loop in a loop; every round writes the whole array.
// The fact k-induction needs: k <= i || a[i] == 7 in the inner loop

var a : [int]int;

procedure main() returns ()
modifies a;
{
    var i, k, n, round : int;
    assume 0 <= i && i < n;
    round := 0;
    while (round < 3) {
        k := 0;
        while (k < n) {
            a[k] := 7;
            k := k + 1;
        }
        round := round + 1;
    }
    assert a[i] == 7;
}
