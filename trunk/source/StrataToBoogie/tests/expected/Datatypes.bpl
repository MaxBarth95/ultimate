type {:strata_datatype} Color;
function Color$tag($x: Color): int;
const {:strata_constructor} Red: Color;
const {:strata_constructor} Green: Color;
const {:strata_constructor} Blue: Color;
function {:strata_tester} Color$2E$2EisRed($x: Color): bool;
function {:strata_tester} Color$2E$2EisGreen($x: Color): bool;
function {:strata_tester} Color$2E$2EisBlue($x: Color): bool;
axiom Color$tag(Red) == 0 && Color$2E$2EisRed(Red) && !Color$2E$2EisGreen(Red) && !Color$2E$2EisBlue(Red);
axiom Color$tag(Green) == 1 && !Color$2E$2EisRed(Green) && Color$2E$2EisGreen(Green) && !Color$2E$2EisBlue(Green);
axiom Color$tag(Blue) == 2 && !Color$2E$2EisRed(Blue) && !Color$2E$2EisGreen(Blue) && Color$2E$2EisBlue(Blue);
type {:strata_datatype} Point;
function {:strata_constructor} MkPoint(x: int, y: int): Point;
function {:strata_tester} Point$2E$2EisMkPoint($x: Point): bool;
function {:strata_selector} Point$2E$2Ex($x: Point): int;
function {:strata_selector} Point$2E$2Ey($x: Point): int;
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
type {:strata_datatype} Forest;
type {:strata_datatype} Tree;
function Forest$tag($x: Forest): int;
function {:strata_rank} Forest$size($x: Forest): int;
const {:strata_constructor} FNil: Forest;
function {:strata_constructor} FCons(first: Tree, rest: Forest): Forest;
function {:strata_tester} Forest$2E$2EisFNil($x: Forest): bool;
function {:strata_tester} Forest$2E$2EisFCons($x: Forest): bool;
function {:strata_selector} Forest$2E$2Efirst($x: Forest): Tree;
function {:strata_selector} Forest$2E$2Erest($x: Forest): Forest;
axiom Forest$tag(FNil) == 0 && Forest$2E$2EisFNil(FNil) && !Forest$2E$2EisFCons(FNil) && Forest$size(FNil) >= 0;
function {:strata_rank} Tree$size($x: Tree): int;
function {:strata_constructor} Node(val: int, kids: Forest): Tree;
function {:strata_tester} Tree$2E$2EisNode($x: Tree): bool;
function {:strata_selector} Tree$2E$2Eval($x: Tree): int;
function {:strata_selector} Tree$2E$2Ekids($x: Tree): Forest;

procedure Enum(c: Color)
{
  var d: Color;
  d := Red;
  assume (d == Red || d == Green || d == Blue);
  assert {:label "red"} Color$2E$2EisRed(d) && (d != Green);
  assume (c == Red || c == Green || c == Blue);
  assert {:label "three"} ((c == Red) || (c == Green)) || (c == Blue);
}

procedure Record(p: Point)
{
  var q: Point;
  assume Point$2E$2EisMkPoint(p) && p == MkPoint(Point$2E$2Ex(p), Point$2E$2Ey(p)) && Point$2E$2EisMkPoint(MkPoint(Point$2E$2Ex(p), 0)) && Point$2E$2Ex(MkPoint(Point$2E$2Ex(p), 0)) == (Point$2E$2Ex(p)) && Point$2E$2Ey(MkPoint(Point$2E$2Ex(p), 0)) == 0;
  q := MkPoint(Point$2E$2Ex(p), 0);
  assume Point$2E$2EisMkPoint(q) && q == MkPoint(Point$2E$2Ex(q), Point$2E$2Ey(q)) && Point$2E$2EisMkPoint(p) && p == MkPoint(Point$2E$2Ex(p), Point$2E$2Ey(p));
  assert {:label "x"} Point$2E$2Ex(q) == Point$2E$2Ex(p);
}

procedure Lists(l: List)
{
  var k: List;
  var h: int;
  assume List$tag(Cons(2, Nil)) == 1 && !List$2E$2EisNil(Cons(2, Nil)) && List$2E$2EisCons(Cons(2, Nil)) && List$2E$2Ehead(Cons(2, Nil)) == 2 && List$2E$2Etail(Cons(2, Nil)) == Nil && List$size(Cons(2, Nil)) >= 0 && List$size(Cons(2, Nil)) > List$size(Nil) && List$tag(Cons(1, Cons(2, Nil))) == 1 && !List$2E$2EisNil(Cons(1, Cons(2, Nil))) && List$2E$2EisCons(Cons(1, Cons(2, Nil))) && List$2E$2Ehead(Cons(1, Cons(2, Nil))) == 1 && List$2E$2Etail(Cons(1, Cons(2, Nil))) == (Cons(2, Nil)) && List$size(Cons(1, Cons(2, Nil))) >= 0 && List$size(Cons(1, Cons(2, Nil))) > List$size(Cons(2, Nil));
  k := Cons(1, Cons(2, Nil));
  assume 0 <= List$tag(k) && List$tag(k) < 2 && (List$2E$2EisNil(k) <==> List$tag(k) == 0) && (List$2E$2EisCons(k) <==> List$tag(k) == 1) && (List$2E$2EisNil(k) ==> k == Nil) && (List$2E$2EisCons(k) ==> k == Cons(List$2E$2Ehead(k), List$2E$2Etail(k)) && List$size(k) > List$size(List$2E$2Etail(k)) && List$size(k) >= 1) && List$size(k) >= 0;
  assert {:label "assert_second_calls_List..tail_0"} List$2E$2EisCons(k);
  assume 0 <= List$tag(k) && List$tag(k) < 2 && (List$2E$2EisNil(k) <==> List$tag(k) == 0) && (List$2E$2EisCons(k) <==> List$tag(k) == 1) && (List$2E$2EisNil(k) ==> k == Nil) && (List$2E$2EisCons(k) ==> k == Cons(List$2E$2Ehead(k), List$2E$2Etail(k)) && List$size(k) > List$size(List$2E$2Etail(k)) && List$size(k) >= 1) && List$size(k) >= 0 && 0 <= List$tag(List$2E$2Etail(k)) && List$tag(List$2E$2Etail(k)) < 2 && (List$2E$2EisNil(List$2E$2Etail(k)) <==> List$tag(List$2E$2Etail(k)) == 0) && (List$2E$2EisCons(List$2E$2Etail(k)) <==> List$tag(List$2E$2Etail(k)) == 1) && (List$2E$2EisNil(List$2E$2Etail(k)) ==> (List$2E$2Etail(k)) == Nil) && (List$2E$2EisCons(List$2E$2Etail(k)) ==> (List$2E$2Etail(k)) == Cons(List$2E$2Ehead(List$2E$2Etail(k)), List$2E$2Etail(List$2E$2Etail(k))) && List$size(List$2E$2Etail(k)) > List$size(List$2E$2Etail(List$2E$2Etail(k))) && List$size(List$2E$2Etail(k)) >= 1) && List$size(List$2E$2Etail(k)) >= 0;
  assert {:label "assert_second_calls_List..head_1"} List$2E$2EisCons(List$2E$2Etail(k));
  assume 0 <= List$tag(k) && List$tag(k) < 2 && (List$2E$2EisNil(k) <==> List$tag(k) == 0) && (List$2E$2EisCons(k) <==> List$tag(k) == 1) && (List$2E$2EisNil(k) ==> k == Nil) && (List$2E$2EisCons(k) ==> k == Cons(List$2E$2Ehead(k), List$2E$2Etail(k)) && List$size(k) > List$size(List$2E$2Etail(k)) && List$size(k) >= 1) && List$size(k) >= 0 && 0 <= List$tag(List$2E$2Etail(k)) && List$tag(List$2E$2Etail(k)) < 2 && (List$2E$2EisNil(List$2E$2Etail(k)) <==> List$tag(List$2E$2Etail(k)) == 0) && (List$2E$2EisCons(List$2E$2Etail(k)) <==> List$tag(List$2E$2Etail(k)) == 1) && (List$2E$2EisNil(List$2E$2Etail(k)) ==> (List$2E$2Etail(k)) == Nil) && (List$2E$2EisCons(List$2E$2Etail(k)) ==> (List$2E$2Etail(k)) == Cons(List$2E$2Ehead(List$2E$2Etail(k)), List$2E$2Etail(List$2E$2Etail(k))) && List$size(List$2E$2Etail(k)) > List$size(List$2E$2Etail(List$2E$2Etail(k))) && List$size(List$2E$2Etail(k)) >= 1) && List$size(List$2E$2Etail(k)) >= 0;
  assert {:label "second"} List$2E$2Ehead(List$2E$2Etail(k)) == 2;
  assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
  h := List$2E$2Ehead(l);
  assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
  if (List$2E$2EisCons(l)) {
    assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
    assert {:label "set_h_calls_List..head_0"} List$2E$2EisCons(l);
    assume 0 <= List$tag(l) && List$tag(l) < 2 && (List$2E$2EisNil(l) <==> List$tag(l) == 0) && (List$2E$2EisCons(l) <==> List$tag(l) == 1) && (List$2E$2EisNil(l) ==> l == Nil) && (List$2E$2EisCons(l) ==> l == Cons(List$2E$2Ehead(l), List$2E$2Etail(l)) && List$size(l) > List$size(List$2E$2Etail(l)) && List$size(l) >= 1) && List$size(l) >= 0;
    h := List$2E$2Ehead(l);
  }
}

procedure Mutual()
{
  var t: Tree;
  assume Tree$2E$2EisNode(Node(2, FNil)) && Tree$2E$2Eval(Node(2, FNil)) == 2 && Tree$2E$2Ekids(Node(2, FNil)) == FNil && Tree$size(Node(2, FNil)) >= 0 && Tree$size(Node(2, FNil)) > Forest$size(FNil) && Forest$tag(FCons(Node(2, FNil), FNil)) == 1 && !Forest$2E$2EisFNil(FCons(Node(2, FNil), FNil)) && Forest$2E$2EisFCons(FCons(Node(2, FNil), FNil)) && Forest$2E$2Efirst(FCons(Node(2, FNil), FNil)) == (Node(2, FNil)) && Forest$2E$2Erest(FCons(Node(2, FNil), FNil)) == FNil && Forest$size(FCons(Node(2, FNil), FNil)) >= 0 && Forest$size(FCons(Node(2, FNil), FNil)) > Tree$size(Node(2, FNil)) && Forest$size(FCons(Node(2, FNil), FNil)) > Forest$size(FNil) && Tree$2E$2EisNode(Node(1, FCons(Node(2, FNil), FNil))) && Tree$2E$2Eval(Node(1, FCons(Node(2, FNil), FNil))) == 1 && Tree$2E$2Ekids(Node(1, FCons(Node(2, FNil), FNil))) == (FCons(Node(2, FNil), FNil)) && Tree$size(Node(1, FCons(Node(2, FNil), FNil))) >= 0 && Tree$size(Node(1, FCons(Node(2, FNil), FNil))) > Forest$size(FCons(Node(2, FNil), FNil));
  t := Node(1, FCons(Node(2, FNil), FNil));
  assume Tree$2E$2EisNode(t) && t == Node(Tree$2E$2Eval(t), Tree$2E$2Ekids(t)) && Tree$size(t) > Forest$size(Tree$2E$2Ekids(t)) && Tree$size(t) >= 1 && Tree$size(t) >= 0 && 0 <= Forest$tag(Tree$2E$2Ekids(t)) && Forest$tag(Tree$2E$2Ekids(t)) < 2 && (Forest$2E$2EisFNil(Tree$2E$2Ekids(t)) <==> Forest$tag(Tree$2E$2Ekids(t)) == 0) && (Forest$2E$2EisFCons(Tree$2E$2Ekids(t)) <==> Forest$tag(Tree$2E$2Ekids(t)) == 1) && (Forest$2E$2EisFNil(Tree$2E$2Ekids(t)) ==> (Tree$2E$2Ekids(t)) == FNil) && (Forest$2E$2EisFCons(Tree$2E$2Ekids(t)) ==> (Tree$2E$2Ekids(t)) == FCons(Forest$2E$2Efirst(Tree$2E$2Ekids(t)), Forest$2E$2Erest(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) > Tree$size(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) > Forest$size(Forest$2E$2Erest(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) >= 1) && Forest$size(Tree$2E$2Ekids(t)) >= 0;
  assert {:label "assert_kid_calls_Forest..first_0"} Forest$2E$2EisFCons(Tree$2E$2Ekids(t));
  assume Tree$2E$2EisNode(t) && t == Node(Tree$2E$2Eval(t), Tree$2E$2Ekids(t)) && Tree$size(t) > Forest$size(Tree$2E$2Ekids(t)) && Tree$size(t) >= 1 && Tree$size(t) >= 0 && 0 <= Forest$tag(Tree$2E$2Ekids(t)) && Forest$tag(Tree$2E$2Ekids(t)) < 2 && (Forest$2E$2EisFNil(Tree$2E$2Ekids(t)) <==> Forest$tag(Tree$2E$2Ekids(t)) == 0) && (Forest$2E$2EisFCons(Tree$2E$2Ekids(t)) <==> Forest$tag(Tree$2E$2Ekids(t)) == 1) && (Forest$2E$2EisFNil(Tree$2E$2Ekids(t)) ==> (Tree$2E$2Ekids(t)) == FNil) && (Forest$2E$2EisFCons(Tree$2E$2Ekids(t)) ==> (Tree$2E$2Ekids(t)) == FCons(Forest$2E$2Efirst(Tree$2E$2Ekids(t)), Forest$2E$2Erest(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) > Tree$size(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) > Forest$size(Forest$2E$2Erest(Tree$2E$2Ekids(t))) && Forest$size(Tree$2E$2Ekids(t)) >= 1) && Forest$size(Tree$2E$2Ekids(t)) >= 0 && Tree$2E$2EisNode(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) && (Forest$2E$2Efirst(Tree$2E$2Ekids(t))) == Node(Tree$2E$2Eval(Forest$2E$2Efirst(Tree$2E$2Ekids(t))), Tree$2E$2Ekids(Forest$2E$2Efirst(Tree$2E$2Ekids(t)))) && Tree$size(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) > Forest$size(Tree$2E$2Ekids(Forest$2E$2Efirst(Tree$2E$2Ekids(t)))) && Tree$size(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) >= 1 && Tree$size(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) >= 0;
  assert {:label "kid"} Tree$2E$2Eval(Forest$2E$2Efirst(Tree$2E$2Ekids(t))) == 2;
}
