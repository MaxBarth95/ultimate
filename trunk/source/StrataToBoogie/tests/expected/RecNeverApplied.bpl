type List;
function List$tag($x: List): int;
function List$size($x: List): int;
const Nil: List;
function Cons(head: int, tail: List): List;
function List$2E$2EisNil($x: List): bool;
function List$2E$2EisCons($x: List): bool;
function List$2E$2Ehead($x: List): int;
function List$2E$2Etail($x: List): List;
axiom List$tag(Nil) == 0 && List$2E$2EisNil(Nil) && !List$2E$2EisCons(Nil) && List$size(Nil) >= 0;

procedure lemma$len_terminates_0()
{
  assert {:label "len_terminates_0"} (forall xs$q0: List :: (0 <= List$tag(xs$q0) && List$tag(xs$q0) < 2 && (List$2E$2EisNil(xs$q0) <==> List$tag(xs$q0) == 0) && (List$2E$2EisCons(xs$q0) <==> List$tag(xs$q0) == 1) && (List$2E$2EisNil(xs$q0) ==> xs$q0 == Nil) && (List$2E$2EisCons(xs$q0) ==> xs$q0 == Cons(List$2E$2Ehead(xs$q0), List$2E$2Etail(xs$q0)) && List$size(xs$q0) > List$size(List$2E$2Etail(xs$q0)) && List$size(xs$q0) >= 1) && List$size(xs$q0) >= 0 && 0 <= List$tag(List$2E$2Etail(xs$q0)) && List$tag(List$2E$2Etail(xs$q0)) < 2 && (List$2E$2EisNil(List$2E$2Etail(xs$q0)) <==> List$tag(List$2E$2Etail(xs$q0)) == 0) && (List$2E$2EisCons(List$2E$2Etail(xs$q0)) <==> List$tag(List$2E$2Etail(xs$q0)) == 1) && (List$2E$2EisNil(List$2E$2Etail(xs$q0)) ==> (List$2E$2Etail(xs$q0)) == Nil) && (List$2E$2EisCons(List$2E$2Etail(xs$q0)) ==> (List$2E$2Etail(xs$q0)) == Cons(List$2E$2Ehead(List$2E$2Etail(xs$q0)), List$2E$2Etail(List$2E$2Etail(xs$q0))) && List$size(List$2E$2Etail(xs$q0)) > List$size(List$2E$2Etail(List$2E$2Etail(xs$q0))) && List$size(List$2E$2Etail(xs$q0)) >= 1) && List$size(List$2E$2Etail(xs$q0)) >= 0 ==> ((!List$2E$2EisNil(xs$q0)) ==> (List$size(List$2E$2Etail(xs$q0)) < List$size(xs$q0)))));
}

function len(xs: List): int;

procedure lemma$down_terminates_0()
{
  assert {:label "down_terminates_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> (0 <= (n$q0 - 1)))));
}

procedure lemma$down_terminates_1()
{
  assert {:label "down_terminates_1"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) < n$q0))));
}

procedure lemma$down_body_calls_down_0()
{
  assert {:label "down_body_calls_down_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) >= 0))));
}

function down$24unguarded(n: int): int;
function down(n: int): int;

procedure P(x: int)
{
  assert {:label "unrelated"} (x + 0) == x;
}
