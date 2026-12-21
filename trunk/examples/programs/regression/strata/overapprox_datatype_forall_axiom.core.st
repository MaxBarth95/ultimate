//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` in an axiom
program Core;

// A `forall` over a datatype in an axiom: an assumption, rejected as in `assume`. Was part of
// regression dt_claims (step 6), which assumed it in a procedure.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
axiom [all]: forall l : List :: p(l);
procedure P() {
  assert [inst]: p(Cons(1, Nil()));
};
