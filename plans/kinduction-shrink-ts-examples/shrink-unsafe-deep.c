extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "shrink-unsafe-deep.c", 2, "reach_error"); }
extern int __VERIFIER_nondet_int(void);

int main() {
  /* E1: reachable, but only after 60 iterations. */
  int c = 0;
  int n = __VERIFIER_nondet_int();
  if (n < 0 || n > 100) return 0;
  for (int i = 0; i < n; i++) {
    c++;
  }
  if (c == 60) reach_error();
  /* E2: unreachable, as in shrink.c. */
  int f = __VERIFIER_nondet_int();
  int j = 0, t = 0;
  int m = __VERIFIER_nondet_int();
  while (j < m) {
    if (f) t++; else t--;
    j++;
  }
  if (f && t < 0) reach_error();
  return 0;
}
