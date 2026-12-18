//#Safe
program Core;

// Twin of study s32a: sibling blocks with the same label; each exit leaves its own block. The
// exporter writes the unique labels L$exit1 and L$exit2. (s32b, a label repeated inside its own
// block, and s32c, a repeated CFG label, are type errors in Strata and the exporter alike.)
// strata verify: [y_value] and [y_value2] pass. Same verdict.
procedure P(c : bool) {
  var y : int := 0;
  L: { if (c) { exit L; } y := 1; }
  L: { if (c) { exit L; } y := int.add(y, 1); }
  assert [y_value]: c ==> y == 0;
  assert [y_value2]: !c ==> y == 2;
};
