import static org.strata.jverify.JVerify.*;

// Handwritten: Java int arithmetic, guarded against wrap-around. Expected: verified.
class OverflowSafe {
    static int inc(int a) {
        precondition(a < 2147483647);
        postcondition((int r) -> r > a);
        return a + 1;
    }
}
