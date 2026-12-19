program Core;

// A program written for Strata's heap API (`strata verify --heap-api on`): without the option,
// `Field` is undeclared, and Strata's type error names it as hosted heap vocabulary. The
// exporter has no such option and reports the heap API as unsupported (exit 4).
const Account.balance : Field int;
procedure P() {
  assert [t]: true;
};
