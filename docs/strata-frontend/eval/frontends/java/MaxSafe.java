import static org.strata.jverify.JVerify.*;

// Handwritten: a branch, the result is the maximum. Expected: verified.
class MaxSafe {
    static int max(int a, int b) {
        postcondition((int r) -> r >= a && r >= b && (r == a || r == b));
        if (a >= b) {
            return a;
        } else {
            return b;
        }
    }
}
