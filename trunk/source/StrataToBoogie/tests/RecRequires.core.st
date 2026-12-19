program Core;

// A ground application of a `rec` function with `requires`: `half(4)` gets its value. At
// `half(int.sub(0, 2))` the precondition is false, so no value is stated (Strata's value there is the
// uninterpreted `half$unguarded(-2)`), and precondition elimination's check fails before it.
rec function half (n : int) : int
  requires int.ge(n, 0);
  decreases n
{ if int.le(n, 1) then 0 else int.add(1, half(int.sub(n, 2))) };
procedure Good() {
  assert [h4]: half(4) == 2;
};
procedure Bad(out r : int) {
  r := half(int.sub(0, 2));
};
