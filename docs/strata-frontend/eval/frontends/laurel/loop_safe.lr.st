// A loop without an invariant: Strata needs one to prove the assertion, Automizer finds one.
procedure main()
  opaque
{
    var i: int := 0;
    var total: int := 0;
    while (i < 10) {
        total := total + 2;
        i := i + 1
    };
    assert total == 20
};
