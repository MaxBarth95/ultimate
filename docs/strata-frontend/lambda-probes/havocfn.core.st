program Core;
procedure P() {
  var g : int -> int;
  havoc g;
  assume [h]: g(1) == 7;
  assert [a]: g(1) == 7;
  assert [b]: g(2) == 7;
};
