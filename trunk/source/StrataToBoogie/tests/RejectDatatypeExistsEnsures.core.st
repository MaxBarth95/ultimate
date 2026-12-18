program Core;

// An `exists` over a datatype in a checked `ensures` is proved in the body: rejected (exit 4).
datatype Option { None(), Some(val : int) };

procedure P(x : int)
spec {
  ensures [exists_some]: exists o : Option :: Option..isSome(o) && Option..val!(o) == x;
}
{
};
