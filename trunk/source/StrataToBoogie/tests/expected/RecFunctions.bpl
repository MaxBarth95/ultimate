procedure lemma$f_terminates_0()
{
  assert {:label "f_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$f_terminates_1()
{
  assert {:label "f_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function f(n: int): int;
axiom (((forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0))))) ==> (forall n: int :: f(n) == (if (n <= 0) then 0 else (f(n - 1) + 1)));

procedure lemma$g_terminates_0()
{
  assert {:label "g_terminates_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> (0 <= (n$q0 - 1)))));
}

procedure lemma$g_terminates_1()
{
  assert {:label "g_terminates_1"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) < n$q0))));
}

procedure lemma$g_body_calls_g_0()
{
  assert {:label "g_body_calls_g_0"} (forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) >= 0))));
}

function g$24unguarded(n: int): int;
function g(n: int): int;
axiom (((forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> (0 <= (n$q0 - 1)))))) && ((forall n$q0: int :: ((n$q0 >= 0) ==> ((n$q0 != 0) ==> ((n$q0 - 1) < n$q0)))))) ==> (forall n: int :: g(n) == (if (n >= 0) then (if (n == 0) then 0 else (g(n - 1) + 2)) else g$24unguarded(n)));

procedure lemma$even_terminates_0()
{
  assert {:label "even_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$even_terminates_1()
{
  assert {:label "even_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

procedure lemma$odd_terminates_0()
{
  assert {:label "odd_terminates_0"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))));
}

procedure lemma$odd_terminates_1()
{
  assert {:label "odd_terminates_1"} (forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)));
}

function even(n: int): bool;
function odd(n: int): bool;
axiom (((forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0))))) ==> (forall n: int :: even(n) == (if (n <= 0) then true else odd(n - 1)));
axiom (((forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0)))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> (0 <= (n$q0 - 1))))) && ((forall n$q0: int :: ((!(n$q0 <= 0)) ==> ((n$q0 - 1) < n$q0))))) ==> (forall n: int :: odd(n) == (if (n <= 0) then false else even(n - 1)));

procedure P()
{
  assert {:label "f2"} f(2) == 2;
  assert {:label "assert_g1_calls_g_0"} 1 >= 0;
  assert {:label "g1"} g(1) == 2;
  assert {:label "e2"} even(2);
}
