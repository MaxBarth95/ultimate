import static org.strata.jverify.JVerify.*;

// Handwritten: a loop with invariants, postcondition wrong. Expected: the postcondition fails.
class LoopUnsafe {
    static int twice(int n) {
        precondition(0 <= n && n <= 1000);
        postcondition((int r) -> r == 2 * n + 1);
        int i = 0;
        int s = 0;
        while (i < n) {
            invariant(0 <= i && i <= n);
            invariant(s == 2 * i);
            i = i + 1;
            s = s + 2;
        }
        return s;
    }
}
