//#Unsafe
program Core;

// From Strata's tests: StrataTest/Languages/Core/Examples/VerdictNamedConstructors.lean
// (verdictNamedConstructorsPgm), unchanged: an enum and a constructor with twenty fields.
// strata verify: [fails_unsat], [fails_sat], [fails_unknown] fail; 3 pass. Same verdict.

datatype Verdict { sat(), unsat(), unknown() };
datatype Big { MkBig(f1: Verdict, f2: Verdict, f3: Verdict, f4: Verdict, f5: Verdict,
                     f6: Verdict, f7: Verdict, f8: Verdict, f9: Verdict, f10: Verdict,
                     f11: Verdict, f12: Verdict, f13: Verdict, f14: Verdict, f15: Verdict,
                     f16: Verdict, f17: Verdict, f18: Verdict, f19: Verdict, f20: Verdict) };

procedure SecondUnsat(x : Big)
  spec { requires [second_unsat]: Big..f2(x) == unsat(); }
{
  assert [holds_unsat]: Big..f2(x) == unsat();
  assert [fails_unsat]: Big..f4(x) == sat();
};

procedure SecondSat(x : Big)
  spec { requires [second_sat]: Big..f2(x) == sat(); }
{
  assert [holds_sat]: Big..f2(x) == sat();
  assert [fails_sat]: Big..f4(x) == sat();
};

procedure SecondUnknown(x : Big)
  spec { requires [second_unknown]: Big..f2(x) == unknown(); }
{
  assert [holds_unknown]: Big..f2(x) == unknown();
  assert [fails_unknown]: Big..f4(x) == sat();
};
