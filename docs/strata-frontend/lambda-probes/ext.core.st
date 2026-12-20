program Core;
procedure P() {
  assert [eq]: (fun x : int => int.add(x, 1)) == (fun y : int => int.add(1, y));
  assert [ne]: (fun x : int => x) == (fun y : int => int.add(y, 1));
};
