function {:builtin "bvsrem"} $bvsrem8($x: bv8, $y: bv8): bv8;
function $abs($x: int): int { if $x >= 0 then $x else -$x }
function $divT($x: int, $y: int): int { if ($x >= 0 && $y >= 0) || ($x <= 0 && $y <= 0) then $abs($x) / $abs($y) else -($abs($x) / $abs($y)) }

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

procedure P(x: int, b: bv8, m: [int]int)
{
  var l: List;
  assume List$tag(Cons(x, Nil)) == 1 && !List$2E$2EisNil(Cons(x, Nil)) && List$2E$2EisCons(Cons(x, Nil)) && List$2E$2Ehead(Cons(x, Nil)) == x && List$2E$2Etail(Cons(x, Nil)) == Nil && List$size(Cons(x, Nil)) >= 0 && List$size(Cons(x, Nil)) > List$size(Nil);
  l := Cons(x, Nil);
  assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
  assert {:label "is_cons"} List$2E$2EisCons(l);
  assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
  assert {:label "head_x"} List$2E$2Ehead(l) == x;
  assume List$tag(Cons(2, Nil)) == 1 && !List$2E$2EisNil(Cons(2, Nil)) && List$2E$2EisCons(Cons(2, Nil)) && List$2E$2Ehead(Cons(2, Nil)) == 2 && List$2E$2Etail(Cons(2, Nil)) == Nil && List$size(Cons(2, Nil)) >= 0 && List$size(Cons(2, Nil)) > List$size(Nil) && List$tag(Cons(1, Cons(2, Nil))) == 1 && !List$2E$2EisNil(Cons(1, Cons(2, Nil))) && List$2E$2EisCons(Cons(1, Cons(2, Nil))) && List$2E$2Ehead(Cons(1, Cons(2, Nil))) == 1 && List$2E$2Etail(Cons(1, Cons(2, Nil))) == (Cons(2, Nil)) && List$size(Cons(1, Cons(2, Nil))) >= 0 && List$size(Cons(1, Cons(2, Nil))) > List$size(Cons(2, Nil));
  assert {:label "len2"} len(Cons(1, Cons(2, Nil))) == 2;
  assert {:label "smod"} $bvsrem8(b, 3bv8) == $bvsrem8(b, 3bv8);
  assert {:label "divT"} $divT(-7, 2) == (-3);
  assert {:label "upd"} m[1 := 5][1] == 5;
}

axiom len(Cons(1, Cons(2, Nil))) == 2;
