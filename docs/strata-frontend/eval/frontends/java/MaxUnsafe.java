import static org.strata.jverify.JVerify.*;

// Handwritten: a branch that returns the minimum. Expected: the postcondition fails.
class MaxUnsafe {
    static int max(int a, int b) {
        postcondition((int r) -> r >= a && r >= b);
        if (a <= b) {
            return a;
        } else {
            return b;
        }
    }
}
