//#Unsafe
// Like Copied.bpl, but every element is one too large.
// The fact k-induction needs: k <= i || list[i] == other[i]

var list, other : [int]int;
var listLength, otherLength : int;

procedure main() returns ()
modifies list, listLength;
{
    var i, k, n, before, v : int;
    assume 0 <= listLength && 0 <= otherLength && 0 <= i && i < otherLength;
    n := otherLength;
    before := listLength;
    listLength := n;
    k := 0;
    while (k < n || k < before) {
        v := 0;
        if (k < n) {
            v := other[k] + 1;
        }
        list[k] := v;
        k := k + 1;
    }
    assert list[i] == other[i];
}
