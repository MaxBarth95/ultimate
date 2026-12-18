//#Safe
program Core;

// Enum: testers, exhaustiveness, distinct constructors.
// strata verify: all 6 goals pass. Same verdict.
datatype Color { Red(), Green(), Blue() };

procedure Testers() {
  var c : Color := Red();
  assert [isRed]: Color..isRed(c);
  assert [notGreen]: !Color..isGreen(c) && !Color..isBlue(c);
  havoc c;
  assume [green]: Color..isGreen(c);
  assert [notRed]: !Color..isRed(c) && c != Blue();
};

procedure Exhaustive(c : Color) {
  assert [exhaustive]: Color..isRed(c) || Color..isGreen(c) || Color..isBlue(c);
  assert [three]: c == Red() || c == Green() || c == Blue();
  assert [differ]: Red() != Green() && Green() != Blue() && Red() != Blue();
};
