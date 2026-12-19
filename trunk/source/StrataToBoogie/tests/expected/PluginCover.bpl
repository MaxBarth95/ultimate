procedure P(x: int) returns (y: int)
{
  y := x;
  assume {:strata_cover "reach", y > 0} true;
}
