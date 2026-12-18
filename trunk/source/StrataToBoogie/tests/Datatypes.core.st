program Core;

// Datatypes: an enum, a record, a recursive list and a mutual block. Constructors, testers and
// selectors are uninterpreted; the exporter assumes facts about the datatype terms that each
// statement mentions (README, "Datatypes").
datatype Color { Red(), Green(), Blue() };
datatype Point { MkPoint(x : int, y : int) };
datatype List { Nil(), Cons(head : int, tail : List) };
datatype Forest { FNil(), FCons(first : Tree, rest : Forest) }
datatype Tree { Node(val : int, kids : Forest) };

procedure Enum(c : Color) {
  var d : Color := Red();
  assert [red]: Color..isRed(d) && d != Green();
  assert [three]: c == Red() || c == Green() || c == Blue();
};

procedure Record(p : Point) {
  var q : Point := MkPoint(Point..x(p), 0);
  assert [x]: Point..x(q) == Point..x(p);
};

procedure Lists(l : List) {
  var k : List := Cons(1, Cons(2, Nil()));
  assert [second]: List..head(List..tail(k)) == 2;
  // The unsafe selector has no check.
  var h : int := List..head!(l);
  if (List..isCons(l)) { h := List..head(l); }
};

procedure Mutual() {
  var t : Tree := Node(1, FCons(Node(2, FNil()), FNil()));
  assert [kid]: Tree..val(Forest..first(Tree..kids(t))) == 2;
};
