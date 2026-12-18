program Core;

// as_bvN (conversion from int) is rejected (exit 4).
procedure P(i : int) {
  var b : bv W8 := as_bv8(i);
};
