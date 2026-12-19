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

procedure P()
{
  assert {:label "ok"} (forall k$q0: List :: (0 <= List$tag(k$q0) && List$tag(k$q0) < 2 && (List$2E$2EisNil(k$q0) <==> List$tag(k$q0) == 0) && (List$2E$2EisCons(k$q0) <==> List$tag(k$q0) == 1) && (List$2E$2EisNil(k$q0) ==> k$q0 == Nil) && (List$2E$2EisCons(k$q0) ==> k$q0 == Cons(List$2E$2Ehead(k$q0), List$2E$2Etail(k$q0)) && List$size(k$q0) > List$size(List$2E$2Etail(k$q0)) && List$size(k$q0) >= 1) && List$size(k$q0) >= 0 ==> (List$2E$2EisNil(k$q0) || List$2E$2EisCons(k$q0))));
  assert {:label "neg"} !(forall k$q0: List :: (0 <= List$tag(k$q0) && List$tag(k$q0) < 2 && (List$2E$2EisNil(k$q0) <==> List$tag(k$q0) == 0) && (List$2E$2EisCons(k$q0) <==> List$tag(k$q0) == 1) && (List$2E$2EisNil(k$q0) ==> k$q0 == Nil) && (List$2E$2EisCons(k$q0) ==> k$q0 == Cons(List$2E$2Ehead(k$q0), List$2E$2Etail(k$q0)) && List$size(k$q0) > List$size(List$2E$2Etail(k$q0)) && List$size(k$q0) >= 1) && List$size(k$q0) >= 0 ==> List$2E$2EisNil(k$q0)));
}
