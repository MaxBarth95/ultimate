program Core;

// `cover` becomes `assume {:strata_cover "reach", y > 0} true`; the plugin rejects it.
procedure P(x : int, out y : int)
{
  y := x;
  cover [reach]: int.gt(y, 0);
};
