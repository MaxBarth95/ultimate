//#Safe
program Core;

// A field of an enum type: a box holds one of two colours, so it is one of two boxes. The
// colour `Box..c(b)` is a term that no statement mentions; its facts come with those of `b`.
// The same with the enum in the box's own (mutual) block, and one level deeper.
// strata verify: all 3 goals pass. Same verdict.
datatype Color { Red(), Green() };
datatype Box { MkBox(c : Color) };
datatype Pt { MkPt(k : Kind) }
datatype Kind { K1(), K2() };
datatype Crate { MkCrate(b : Box) };

procedure P(b : Box, p : Pt, cr : Crate) {
  assert [two]: b == MkBox(Red()) || b == MkBox(Green());
  assert [mutual]: p == MkPt(K1()) || p == MkPt(K2());
  assert [deeper]: cr == MkCrate(MkBox(Red())) || cr == MkCrate(MkBox(Green()));
};
