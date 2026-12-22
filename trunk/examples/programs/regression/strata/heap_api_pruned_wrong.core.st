//#Unsafe
program Core;

// A program written for Strata's heap API (`strata verify --heap-api on`): without the option,
// `Field` is undeclared, and Strata's type error names it as hosted heap vocabulary. The
// exporter then reads it as `--heap-api on` does (step 13): Strata elaborates the heap to
// ordinary Core datatypes and functions, which are exported as any others. They include a type
// with parameters and datatype quantifiers in function bodies, which the plugin rejected until
// it dropped what the program does not reach (pruning.md); a write and a read do not reach them.
// strata verify --heap-api on: [t] unknown (a real violation: the read gives 1).
const Account.balance : Field int;
procedure P(inout h : Heap, r : Ref) {
  h := Heap.write(h, r, Account.balance, 1);
  assert [t]: Heap.read(h, r, Account.balance) == 2;
};
