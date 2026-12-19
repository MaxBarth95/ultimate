type {:strata_datatype} Option;
function Option$tag($x: Option): int;
const {:strata_constructor} None: Option;
function {:strata_constructor} Some(val: int): Option;
function {:strata_tester} Option$2E$2EisNone($x: Option): bool;
function {:strata_tester} Option$2E$2EisSome($x: Option): bool;
function {:strata_selector} Option$2E$2Eval($x: Option): int;
axiom Option$tag(None) == 0 && Option$2E$2EisNone(None) && !Option$2E$2EisSome(None);
const dflt: Option;
axiom Option$tag(Some(0)) == 1 && !Option$2E$2EisNone(Some(0)) && Option$2E$2EisSome(Some(0)) && Option$2E$2Eval(Some(0)) == 0;
axiom dflt == Some(0);
axiom 0 <= Option$tag(dflt) && Option$tag(dflt) < 2 && (Option$2E$2EisNone(dflt) <==> Option$tag(dflt) == 0) && (Option$2E$2EisSome(dflt) <==> Option$tag(dflt) == 1) && (Option$2E$2EisNone(dflt) ==> dflt == None) && (Option$2E$2EisSome(dflt) ==> dflt == Some(Option$2E$2Eval(dflt)));
axiom {:strata_axiom} Option$2E$2EisSome(dflt);
axiom {:strata_axiom} (forall x$q0: int :: (Option$tag(Some(x$q0)) == 1 && !Option$2E$2EisNone(Some(x$q0)) && Option$2E$2EisSome(Some(x$q0)) && Option$2E$2Eval(Some(x$q0)) == x$q0 ==> (Option$2E$2Eval(Some(x$q0)) == x$q0)));

procedure {:strata_generated} lemma$getOr_body_calls_Option$2E$2Eval_0()
{
  assert {:label "getOr_body_calls_Option..val_0"} (forall o$q0: Option :: (0 <= Option$tag(o$q0) && Option$tag(o$q0) < 2 && (Option$2E$2EisNone(o$q0) <==> Option$tag(o$q0) == 0) && (Option$2E$2EisSome(o$q0) <==> Option$tag(o$q0) == 1) && (Option$2E$2EisNone(o$q0) ==> o$q0 == None) && (Option$2E$2EisSome(o$q0) ==> o$q0 == Some(Option$2E$2Eval(o$q0))) ==> (forall d$q1: int :: (Option$2E$2EisSome(o$q0) ==> Option$2E$2EisSome(o$q0)))));
}

function getOr(o: Option, d: int): int { if Option$2E$2EisSome(o) then Option$2E$2Eval(o) else d }
function wrap(x: int): Option { Some(x) }

procedure {:strata_generated} lemma$Callee_pre_free_val_calls_Option$2E$2Eval_0()
{
  assert {:label "Callee_pre_free_val_calls_Option..val_0"} (forall o$q0: Option :: (0 <= Option$tag(o$q0) && Option$tag(o$q0) < 2 && (Option$2E$2EisNone(o$q0) <==> Option$tag(o$q0) == 0) && (Option$2E$2EisSome(o$q0) <==> Option$tag(o$q0) == 1) && (Option$2E$2EisNone(o$q0) ==> o$q0 == None) && (Option$2E$2EisSome(o$q0) ==> o$q0 == Some(Option$2E$2Eval(o$q0))) ==> (forall r$q1: int :: (Option$2E$2EisSome(o$q0) ==> Option$2E$2EisSome(o$q0)))));
}

procedure {:strata_generated} lemma$Callee_post_r_val_calls_Option$2E$2Eval_0()
{
  assert {:label "Callee_post_r_val_calls_Option..val_0"} (forall o$q0: Option :: (0 <= Option$tag(o$q0) && Option$tag(o$q0) < 2 && (Option$2E$2EisNone(o$q0) <==> Option$tag(o$q0) == 0) && (Option$2E$2EisSome(o$q0) <==> Option$tag(o$q0) == 1) && (Option$2E$2EisNone(o$q0) ==> o$q0 == None) && (Option$2E$2EisSome(o$q0) ==> o$q0 == Some(Option$2E$2Eval(o$q0))) ==> (forall r$q1: int :: (Option$2E$2EisSome(o$q0) ==> ((Option$2E$2Eval(o$q0) != 1) ==> Option$2E$2EisSome(o$q0))))));
}

procedure Callee(o: Option) returns (r: int)
  free requires 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  requires 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o))) ==> Option$2E$2EisSome(o);
  free requires 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o))) && (Option$2E$2Eval(o) != 1);
  free ensures 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  ensures 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o))) ==> (r == Option$2E$2Eval(o));
{
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  assert {:label "set_r_calls_Option..val_0"} Option$2E$2EisSome(o);
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  r := Option$2E$2Eval(o);
}

procedure Caller(n: int)
{
  var r: int;
  var o: Option;
  havoc r;
  assume Option$tag(Some(n)) == 1 && !Option$2E$2EisNone(Some(n)) && Option$2E$2EisSome(Some(n)) && Option$2E$2Eval(Some(n)) == n;
  o := Some(n);
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  assume Option$2E$2Eval(o) != 1;
  call r := Callee(o);
  assert {:label "r_n"} r == n;
  assume Option$tag(Some(n)) == 1 && !Option$2E$2EisNone(Some(n)) && Option$2E$2EisSome(Some(n)) && Option$2E$2Eval(Some(n)) == n && 0 <= Option$tag(wrap(n)) && Option$tag(wrap(n)) < 2 && (Option$2E$2EisNone(wrap(n)) <==> Option$tag(wrap(n)) == 0) && (Option$2E$2EisSome(wrap(n)) <==> Option$tag(wrap(n)) == 1) && (Option$2E$2EisNone(wrap(n)) ==> (wrap(n)) == None) && (Option$2E$2EisSome(wrap(n)) ==> (wrap(n)) == Some(Option$2E$2Eval(wrap(n))));
  assert {:label "wrap"} getOr(wrap(n), 0) == n;
  assert {:label "assume_ex_calls_Option..val_0"} (forall p$q0: Option :: (0 <= Option$tag(p$q0) && Option$tag(p$q0) < 2 && (Option$2E$2EisNone(p$q0) <==> Option$tag(p$q0) == 0) && (Option$2E$2EisSome(p$q0) <==> Option$tag(p$q0) == 1) && (Option$2E$2EisNone(p$q0) ==> p$q0 == None) && (Option$2E$2EisSome(p$q0) ==> p$q0 == Some(Option$2E$2Eval(p$q0))) ==> (Option$2E$2EisSome(p$q0) ==> Option$2E$2EisSome(p$q0))));
  assume (exists p$q0: Option :: (0 <= Option$tag(p$q0) && Option$tag(p$q0) < 2 && (Option$2E$2EisNone(p$q0) <==> Option$tag(p$q0) == 0) && (Option$2E$2EisSome(p$q0) <==> Option$tag(p$q0) == 1) && (Option$2E$2EisNone(p$q0) ==> p$q0 == None) && (Option$2E$2EisSome(p$q0) ==> p$q0 == Some(Option$2E$2Eval(p$q0))) && (Option$2E$2EisSome(p$q0) && (Option$2E$2Eval(p$q0) == n))));
  assert {:label "assert_nested_calls_Option..val_0"} (forall a$q0: int :: (Option$tag(Some(a$q0)) == 1 && !Option$2E$2EisNone(Some(a$q0)) && Option$2E$2EisSome(Some(a$q0)) && Option$2E$2Eval(Some(a$q0)) == a$q0 ==> (forall p$q1: Option :: (0 <= Option$tag(p$q1) && Option$tag(p$q1) < 2 && (Option$2E$2EisNone(p$q1) <==> Option$tag(p$q1) == 0) && (Option$2E$2EisSome(p$q1) <==> Option$tag(p$q1) == 1) && (Option$2E$2EisNone(p$q1) ==> p$q1 == None) && (Option$2E$2EisSome(p$q1) ==> p$q1 == Some(Option$2E$2Eval(p$q1))) ==> ((p$q1 == Some(a$q0)) ==> Option$2E$2EisSome(p$q1))))));
  assert {:label "nested"} (forall a$q0: int :: (Option$tag(Some(a$q0)) == 1 && !Option$2E$2EisNone(Some(a$q0)) && Option$2E$2EisSome(Some(a$q0)) && Option$2E$2Eval(Some(a$q0)) == a$q0 ==> (forall p$q1: Option :: (0 <= Option$tag(p$q1) && Option$tag(p$q1) < 2 && (Option$2E$2EisNone(p$q1) <==> Option$tag(p$q1) == 0) && (Option$2E$2EisSome(p$q1) <==> Option$tag(p$q1) == 1) && (Option$2E$2EisNone(p$q1) ==> p$q1 == None) && (Option$2E$2EisSome(p$q1) ==> p$q1 == Some(Option$2E$2Eval(p$q1))) ==> ((p$q1 == Some(a$q0)) ==> (Option$2E$2Eval(p$q1) == a$q0))))));
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  while (Option$2E$2EisSome(o) && (Option$2E$2Eval(o) > 0))
    invariant Option$2E$2EisSome(o);
  {
    assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
    assert {:label "set_o_calls_Option..val_0"} Option$2E$2EisSome(o);
    assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o))) && Option$tag(Some(Option$2E$2Eval(o) - 1)) == 1 && !Option$2E$2EisNone(Some(Option$2E$2Eval(o) - 1)) && Option$2E$2EisSome(Some(Option$2E$2Eval(o) - 1)) && Option$2E$2Eval(Some(Option$2E$2Eval(o) - 1)) == (Option$2E$2Eval(o) - 1);
    o := Some(Option$2E$2Eval(o) - 1);
    assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  }
}

procedure Cfg(o: Option) returns (r: int)
{
entry:
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  goto entry$t1, entry$f1;
entry$t1:
  assume Option$2E$2EisSome(o);
  goto has;
entry$f1:
  assume !Option$2E$2EisSome(o);
  goto empty;
has:
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  assert {:label "set_r_calls_Option..val_0"} Option$2E$2EisSome(o);
  assume 0 <= Option$tag(o) && Option$tag(o) < 2 && (Option$2E$2EisNone(o) <==> Option$tag(o) == 0) && (Option$2E$2EisSome(o) <==> Option$tag(o) == 1) && (Option$2E$2EisNone(o) ==> o == None) && (Option$2E$2EisSome(o) ==> o == Some(Option$2E$2Eval(o)));
  r := Option$2E$2Eval(o);
  return;
empty:
  r := 0;
  return;
}
