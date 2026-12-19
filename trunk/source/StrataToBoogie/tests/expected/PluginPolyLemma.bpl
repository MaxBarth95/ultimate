function id<T>(x: T): T { x }

procedure lemma$idEq<T>()
{
  assert {:label "idEq"} (forall x$q0: T :: (id(x$q0) == x$q0));
}
