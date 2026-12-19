procedure P() returns (y: int)
  ensures y == 0;
{
entry:
  y := 0;
  goto done;
dead:
  goto done;
done:
  return;
}
