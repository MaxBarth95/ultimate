//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `forall` over `int` with the datatype term `h(v)` of its variable in an assumption
program Core;

// As unsupported_dt_term_map_index, with an uninterpreted function of the bound variable.
// strata verify: [unreach] unknown.
datatype List { Nil(), Cons(head : int, tail : List) };

function h(v : int) : List;

procedure F() {
  assume forall v : int :: List..isNil(h(v)) && List..isCons(h(v));
  assert [unreach]: false;
};
