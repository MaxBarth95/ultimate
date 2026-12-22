//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: lambda whose body has the datatype term `col(z)`
program Core;

// As unsupported_lambda_datatype_term, with a value of an enumeration: without the fact
// `col(1) == Red() || col(1) == Green()` the assumption does not cut the path, and the step-15
// plugin reported a false UNSAFE (plans/strata-datatype-terms.md).
// strata verify: [unreach] passes.
datatype Color { Red(), Green() };

function col(v : int) : Color;

procedure LE() {
  var f : int -> bool := fun z : int => !(col(z) == Red()) && !(col(z) == Green());
  assume f(1);
  assert [unreach]: false;
};
