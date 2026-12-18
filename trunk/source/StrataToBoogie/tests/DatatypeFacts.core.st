program Core;

// Where the exporter puts the facts about datatype terms: before a statement, as `free` clauses
// and hypotheses of a contract, guarding a quantifier's body, as axioms, at the loop head (before
// the loop and at the end of its body), before a CFG branch, and for the body of a function
// that Ultimate expands at a call.
datatype Option { None(), Some(val : int) };

const dflt : Option := Some(0);
axiom [some_dflt]: Option..isSome(dflt);
axiom [all]: forall o : Option :: Option..isNone(o) || Option..isSome(o);
function getOr(o : Option, d : int) : int { if Option..isSome(o) then Option..val(o) else d }
function wrap(x : int) : Option { Some(x) }

procedure Callee(o : Option, out r : int)
spec {
  requires [is_some]: Option..isSome(o);
  free requires [free_val]: Option..val(o) != 1;
  ensures [r_val]: r == Option..val(o);
}
{
  r := Option..val(o);
};

procedure Caller(n : int) {
  var r : int;
  var o : Option := Some(n);
  call Callee(o, out r);
  assert [r_n]: r == n;
  assert [wrap]: getOr(wrap(n), 0) == n;
  assume [ex]: exists p : Option :: Option..isSome(p) && Option..val(p) == n;
  assert [nested]: forall a : int :: forall p : Option :: p == Some(a) ==> Option..val(p) == a;
  while (Option..isSome(o) && int.gt(Option..val!(o), 0))
    invariant Option..isSome(o)
  {
    o := Some(int.sub(Option..val(o), 1));
  }
};

procedure Cfg(o : Option, out r : int)
cfg entry {
  entry: {
    branch (Option..isSome(o)) goto has else goto empty;
  }
  has: {
    r := Option..val(o);
    return;
  }
  empty: {
    r := 0;
    return;
  }
};
