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

procedure {:strata_generated} {:strata_termination} lemma$len_terminates_0()
{
  assert {:label "len_terminates_0"} (forall xs$q0: List :: (0 <= List$tag(xs$q0) && List$tag(xs$q0) < 2 && (List$2E$2EisNil(xs$q0) <==> List$tag(xs$q0) == 0) && (List$2E$2EisCons(xs$q0) <==> List$tag(xs$q0) == 1) && (List$2E$2EisNil(xs$q0) ==> xs$q0 == Nil) && (List$2E$2EisCons(xs$q0) ==> xs$q0 == Cons(List$2E$2Ehead(xs$q0), List$2E$2Etail(xs$q0)) && List$size(xs$q0) > List$size(List$2E$2Etail(xs$q0)) && List$size(xs$q0) >= 1) && List$size(xs$q0) >= 0 && 0 <= List$tag(List$2E$2Etail(xs$q0)) && List$tag(List$2E$2Etail(xs$q0)) < 2 && (List$2E$2EisNil(List$2E$2Etail(xs$q0)) <==> List$tag(List$2E$2Etail(xs$q0)) == 0) && (List$2E$2EisCons(List$2E$2Etail(xs$q0)) <==> List$tag(List$2E$2Etail(xs$q0)) == 1) && (List$2E$2EisNil(List$2E$2Etail(xs$q0)) ==> (List$2E$2Etail(xs$q0)) == Nil) && (List$2E$2EisCons(List$2E$2Etail(xs$q0)) ==> (List$2E$2Etail(xs$q0)) == Cons(List$2E$2Ehead(List$2E$2Etail(xs$q0)), List$2E$2Etail(List$2E$2Etail(xs$q0))) && List$size(List$2E$2Etail(xs$q0)) > List$size(List$2E$2Etail(List$2E$2Etail(xs$q0))) && List$size(List$2E$2Etail(xs$q0)) >= 1) && List$size(List$2E$2Etail(xs$q0)) >= 0 ==> ((forall x$q1: List :: (0 <= List$tag(x$q1) && List$tag(x$q1) < 2 && (List$2E$2EisNil(x$q1) <==> List$tag(x$q1) == 0) && (List$2E$2EisCons(x$q1) <==> List$tag(x$q1) == 1) && (List$2E$2EisNil(x$q1) ==> x$q1 == Nil) && (List$2E$2EisCons(x$q1) ==> x$q1 == Cons(List$2E$2Ehead(x$q1), List$2E$2Etail(x$q1)) && List$size(x$q1) > List$size(List$2E$2Etail(x$q1)) && List$size(x$q1) >= 1) && List$size(x$q1) >= 0 ==> (List$size(x$q1) >= 0))) ==> ((forall head$q1: int :: (forall tail$q2: List :: (0 <= List$tag(tail$q2) && List$tag(tail$q2) < 2 && (List$2E$2EisNil(tail$q2) <==> List$tag(tail$q2) == 0) && (List$2E$2EisCons(tail$q2) <==> List$tag(tail$q2) == 1) && (List$2E$2EisNil(tail$q2) ==> tail$q2 == Nil) && (List$2E$2EisCons(tail$q2) ==> tail$q2 == Cons(List$2E$2Ehead(tail$q2), List$2E$2Etail(tail$q2)) && List$size(tail$q2) > List$size(List$2E$2Etail(tail$q2)) && List$size(tail$q2) >= 1) && List$size(tail$q2) >= 0 && List$tag(Cons(head$q1, tail$q2)) == 1 && !List$2E$2EisNil(Cons(head$q1, tail$q2)) && List$2E$2EisCons(Cons(head$q1, tail$q2)) && List$2E$2Ehead(Cons(head$q1, tail$q2)) == head$q1 && List$2E$2Etail(Cons(head$q1, tail$q2)) == tail$q2 && List$size(Cons(head$q1, tail$q2)) >= 0 && List$size(Cons(head$q1, tail$q2)) > List$size(tail$q2) ==> (List$size(tail$q2) < List$size(Cons(head$q1, tail$q2)))))) ==> ((forall x$q1: List :: (0 <= List$tag(x$q1) && List$tag(x$q1) < 2 && (List$2E$2EisNil(x$q1) <==> List$tag(x$q1) == 0) && (List$2E$2EisCons(x$q1) <==> List$tag(x$q1) == 1) && (List$2E$2EisNil(x$q1) ==> x$q1 == Nil) && (List$2E$2EisCons(x$q1) ==> x$q1 == Cons(List$2E$2Ehead(x$q1), List$2E$2Etail(x$q1)) && List$size(x$q1) > List$size(List$2E$2Etail(x$q1)) && List$size(x$q1) >= 1) && List$size(x$q1) >= 0 ==> ((!List$2E$2EisNil(x$q1)) ==> (List$size(x$q1) >= 1)))) ==> ((!List$2E$2EisNil(xs$q0)) ==> (List$size(List$2E$2Etail(xs$q0)) < List$size(xs$q0))))))));
}

function {:strata_rec} len(xs: List): int;
axiom {:strata_rec_def "len"} (forall xs: List :: len(xs) == if List$2E$2EisNil(xs) then 0 else (1 + len(List$2E$2Etail(xs))));

procedure {:strata_generated} {:strata_termination} lemma$down_terminates_0()
{
  assert {:label "down_terminates_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> (0 <= (n$q0 - 1)))));
}

procedure {:strata_generated} {:strata_termination} lemma$down_terminates_1()
{
  assert {:label "down_terminates_1"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) < n$q0))));
}

procedure {:strata_generated} lemma$down_body_calls_down_0()
{
  assert {:label "down_body_calls_down_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) >= 0))));
}

function down$24unguarded(n: int): int;
function {:strata_rec} down(n: int): int;
axiom {:strata_rec_def "down"} (forall n: int :: down(n) == if (n >= 0) then (if (n == 0) then 0 else down(n - 1)) else down$24unguarded(n));

procedure P(x: int)
{
  assert {:label "unrelated"} (x + 0) == x;
}
