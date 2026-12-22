//#Unsafe
program Core;

// Wrong twin of dt_term_forall_assumed: the assumption holds whenever `a` is not 0, so the
// assertion is reachable.
//#Result: assertion unreach can be violated
// strata verify: [unreach] fails. Same verdict.
datatype Point { MkPoint(x : int, y : int) };

procedure Q(a : int) {
  assume forall v : int :: !(Point..y(MkPoint(v, 0)) == a);
  assert [unreach]: false;
};
