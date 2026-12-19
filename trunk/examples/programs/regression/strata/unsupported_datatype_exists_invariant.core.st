//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `Option` in a formula that is proved
program Core;

// An `exists` over a datatype in a loop invariant is proved on entry and after each iteration:
// rejected.
datatype Option { None(), Some(val : int) };

procedure P(n : int) {
  var i : int := 0;
  while (int.lt(i, n))
    invariant exists o : Option :: Option..isSome(o) && Option..val!(o) == i
  {
    i := int.add(i, 1);
  }
};
