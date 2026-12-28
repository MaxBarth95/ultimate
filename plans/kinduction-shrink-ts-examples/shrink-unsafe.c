extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__ ((__nothrow__ , __leaf__)) __attribute__ ((__noreturn__));
void reach_error() { __assert_fail("0", "shrink-unsafe.c", 2, "reach_error"); }
extern int __VERIFIER_nondet_int(void);

int main() {
  /* E1: every run of the first loop is bounded, so k-induction proves E1 by its forward condition. Trace abstraction
     finds no invariant for the hash and has to rule out every number of iterations on its own. */
  unsigned int h = 17;
  int n = __VERIFIER_nondet_int();
  if (n < 0 || n > 10) return 0;
  for (int i = 0; i < n; i++) {
    h = h * 31 + 7;
  }
  if (h == 4108104497u) reach_error(); /* reached for n = 10 */
  /* E2: needs the disjunctive invariant (f && t >= 0) || (!f && t <= 0), which is not k-inductive, and the loop is
     unbounded, so the forward condition fails too. Trace abstraction proves it by keeping f != 0 and f == 0 apart. */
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
