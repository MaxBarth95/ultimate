//#Unsafe
program Core;

// Enum: a colour that is neither red nor green may be blue.
//#Result: assertion red_or_green can be violated
// strata verify: [red_or_green] fails. Same verdict.
datatype Color { Red(), Green(), Blue() };

procedure P(c : Color) {
  assert [red_or_green]: Color..isRed(c) || Color..isGreen(c);
};
