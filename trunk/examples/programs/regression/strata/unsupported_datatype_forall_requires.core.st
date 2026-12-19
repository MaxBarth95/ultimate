//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `List` in a `requires`, which the calls prove and the body assumes
program Core;

// A `forall` over a datatype in the `requires` of a procedure with a body: the body assumes it
// (and the calls prove it), so it is rejected. Was part of regression dt_quant_allowed
// (step 6), as an `assume`.
datatype List { Nil(), Cons(head : int, tail : List) };
function p(l : List) : bool;
procedure P(x : int)
spec { requires [p_all]: forall k : List :: List..isCons(k) ==> p(k); }
{
  assert [one]: p(Cons(x, Nil()));
};
