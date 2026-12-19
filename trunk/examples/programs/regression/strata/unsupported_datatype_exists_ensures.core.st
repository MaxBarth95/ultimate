//#Unsupported
// The exporter writes this program (PLAN.md, "Who supports what"); the plugin rejects it.
//#Result: unsupported: `exists` over `Option` in an `ensures`, which the body proves
program Core;

// An `exists` over a datatype in a checked `ensures` is proved in the body: rejected.
datatype Option { None(), Some(val : int) };

procedure P(x : int)
spec {
  ensures [exists_some]: exists o : Option :: Option..isSome(o) && Option..val!(o) == x;
}
{
};
