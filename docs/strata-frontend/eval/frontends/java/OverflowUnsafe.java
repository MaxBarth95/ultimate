import static org.strata.jverify.JVerify.*;

// Handwritten: Java int arithmetic wraps around. Expected: the postcondition fails for a = Integer.MAX_VALUE.
class OverflowUnsafe {
    static int inc(int a) {
        postcondition((int r) -> r > a);
        return a + 1;
    }
}
