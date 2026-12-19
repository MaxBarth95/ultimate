type {:strata_datatype} List;
function List$tag($x: List): int;
function {:strata_rank} List$size($x: List): int;
const {:strata_constructor} Nil: List;
function {:strata_constructor} Cons(head: int, tail: List): List;
function {:strata_tester} List$2E$2EisNil($x: List): bool;
function {:strata_tester} List$2E$2EisCons($x: List): bool;
function {:strata_selector} List$2E$2Ehead($x: List): int;
function {:strata_selector} List$2E$2Etail($x: List): List;
axiom List$tag(Nil) == 0 && List$2E$2EisNil(Nil) && !List$2E$2EisCons(Nil) && List$size(Nil) >= 0;
function p(l: List): bool;
axiom {:strata_axiom} (forall l$q0: List :: (0 <= List$tag(l$q0) && List$tag(l$q0) < 2 && (List$2E$2EisNil(l$q0) <==> List$tag(l$q0) == 0) && (List$2E$2EisCons(l$q0) <==> List$tag(l$q0) == 1) && (List$2E$2EisNil(l$q0) ==> l$q0 == Nil) && (List$2E$2EisCons(l$q0) ==> l$q0 == Cons(List$2E$2Ehead(l$q0), List$2E$2Etail(l$q0)) && List$size(l$q0) > List$size(List$2E$2Etail(l$q0)) && List$size(l$q0) >= 1) && List$size(l$q0) >= 0 ==> p(l$q0)));

procedure P()
{
  assume List$tag(Cons(1, Nil)) == 1 && !List$2E$2EisNil(Cons(1, Nil)) && List$2E$2EisCons(Cons(1, Nil)) && List$2E$2Ehead(Cons(1, Nil)) == 1 && List$2E$2Etail(Cons(1, Nil)) == Nil && List$size(Cons(1, Nil)) >= 0 && List$size(Cons(1, Nil)) > List$size(Nil);
  assert {:label "inst"} p(Cons(1, Nil));
}
