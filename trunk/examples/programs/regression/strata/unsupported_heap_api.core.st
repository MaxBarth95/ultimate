//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: type `Field` with parameters
//#NotInResult: the heap API
program Core;

// A program written for Strata's heap API (`strata verify --heap-api on`): without the option,
// `Field` is undeclared, and Strata's type error names it as hosted heap vocabulary. The
// exporter then reads it as `--heap-api on` does (step 13): Strata elaborates the heap to
// ordinary Core datatypes and functions, which are exported as any others. Here they include
// a type with parameters and datatype quantifiers in function bodies, so the plugin rejects the
// program (until step 14 also for its lambdas, which step 15 supports).
const Account.balance : Field int;
procedure P() {
  assert [t]: true;
};
