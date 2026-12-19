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

procedure P(x: int, l: List)
{
  assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0 && List$tag(Cons(x, l)) == 1 && !List$2E$2EisNil(Cons(x, l)) && List$2E$2EisCons(Cons(x, l)) && List$2E$2Ehead(Cons(x, l)) == x && List$2E$2Etail(Cons(x, l)) == l && List$size(Cons(x, l)) >= 0 && List$size(Cons(x, l)) > List$size(l);
  assert {:label "given"} (exists k$q0: List :: (0 <= List$tag(k$q0) && List$tag(k$q0) < 2 && (List$2E$2EisNil(k$q0) <==> List$tag(k$q0) == 0) && (List$2E$2EisCons(k$q0) <==> List$tag(k$q0) == 1) && (List$2E$2EisNil(k$q0) ==> k$q0 == Nil) && (List$2E$2EisCons(k$q0) ==> k$q0 == Cons(List$2E$2Ehead(k$q0), List$2E$2Etail(k$q0)) && List$size(k$q0) > List$size(List$2E$2Etail(k$q0)) && List$size(k$q0) >= 1) && List$size(k$q0) >= 0 && ((k$q0 == Cons(x, l)) && (List$2E$2Ehead(k$q0) == x))));
}
