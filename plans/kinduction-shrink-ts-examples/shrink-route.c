extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "shrink-route.c", 2, "reach_error"); }
extern int __VERIFIER_nondet_int(void);

int main() {
  /* The then-branch of the outer loop goes from its head h straight to the head of the second inner loop i2. It is
     dead, since x never gets negative. The else-branch goes through the first inner loop i1 to i2 as well. So i2 stays
     reachable from h over live letters, and only a search inside the edge's own region drops the dead edge h -> i2. */
  int x = 0, y = 0;
  while (__VERIFIER_nondet_int()) {
    if (x < 0) {
      y = 1;
    } else {
      while (__VERIFIER_nondet_int()) {
        if (x < 1000000) x++;
      }
    }
    while (__VERIFIER_nondet_int()) {
      if (x < 1000000) x++;
    }
  }
  if (y == 1) reach_error();
  return 0;
}
