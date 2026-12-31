//#Unsafe
// Like Cleared.bpl, but writes 1.
// The fact k-induction needs: k <= i || list[i] == 0

function { :const_array }
   const~array(value : int) returns ([int]int);

var list : [int]int;
var listLength : int;

procedure main() returns ()
modifies list, listLength;
{
    var zero : [int]int;
    var i, k, n, before, v : int;
    assume 0 <= i && i < listLength;
    before := listLength;
    listLength := 0;
    zero := const~array(0);
    n := listLength;
    k := 0;
    while (k < n || k < before) {
        v := 1;
        if (k < n) {
            v := zero[k];
        }
        list[k] := v;
        k := k + 1;
    }
    assert listLength == 0 && list[i] == 0;
}
