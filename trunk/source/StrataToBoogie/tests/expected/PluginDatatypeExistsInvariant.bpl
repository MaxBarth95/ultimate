type {:strata_datatype} Option;
function Option$tag($x: Option): int;
const {:strata_constructor} None: Option;
function {:strata_constructor} Some(val: int): Option;
function {:strata_tester} Option$2E$2EisNone($x: Option): bool;
function {:strata_tester} Option$2E$2EisSome($x: Option): bool;
function {:strata_selector} Option$2E$2Eval($x: Option): int;
axiom Option$tag(None) == 0 && Option$2E$2EisNone(None) && !Option$2E$2EisSome(None);

procedure P(n: int)
{
  var i: int;
  i := 0;
  while (i < n)
    invariant (exists o$q0: Option :: (0 <= Option$tag(o$q0) && Option$tag(o$q0) < 2 && (Option$2E$2EisNone(o$q0) <==> Option$tag(o$q0) == 0) && (Option$2E$2EisSome(o$q0) <==> Option$tag(o$q0) == 1) && (Option$2E$2EisNone(o$q0) ==> o$q0 == None) && (Option$2E$2EisSome(o$q0) ==> o$q0 == Some(Option$2E$2Eval(o$q0))) && (Option$2E$2EisSome(o$q0) && (Option$2E$2Eval(o$q0) == i))));
  {
    i := i + 1;
  }
}
