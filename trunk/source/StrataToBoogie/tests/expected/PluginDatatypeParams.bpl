type {:strata_datatype} Pair a;
function {:strata_constructor} MkPair<a>(fst: a, snd: a): Pair a;
function {:strata_tester} Pair$2E$2EisMkPair<a>($x: Pair a): bool;
function {:strata_selector} Pair$2E$2Efst<a>($x: Pair a): a;
function {:strata_selector} Pair$2E$2Esnd<a>($x: Pair a): a;

procedure P(p: Pair int)
{
  assert {:label "f"} Pair$2E$2Efst(p) == Pair$2E$2Efst(p);
}
