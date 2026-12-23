# Writer report for strata-core-cfg-export (sent 2026-12-22)

The session ended before answering; resend when it runs again. The log and strata verify paths at the end are in
the job's tmp dir and may be gone.

```
Writer bug (cfg-smt export, Strata-fork cfg-export, exports in /tmp/claude-1000/s/371335956115/scratchpad/s10/out): values of type cpString that come from functions or constants are not constrained to valid encodings. This gives wrong counterexamples (wrong UNSAFE) on checks that hold in Core.
From session strata-strings (Ultimate string support, branch strata-strings). Found with a probe reader that accepts strings; every counterexample was compared with `strata verify`.

What happens: a cpString becomes an SMT String with two chars per code point. Procedure parameters get the well-formedness assume `(and (= (mod (str.len s) 2) 0) (str.in_re s (re.* (re.++ (re.range "\u{0}" "\u{43f}") (re.range "\u{10000}" "\u{103ff}")))))`. A result of a declared function (`(declare-fun g (Int) String)`) or a constant of type cpString gets no such axiom. So `(g 0)` may be `"x"`: `cpstr.len` = `(div (str.len (g 0)) 2)` = 0, yet `(g 0) != ""`.

Minimal reproducer (e_f67636e919, check `spurious`):
  function g(n : int) : cpString;
  procedure S() { assert [spurious]: cpstr.len(g(0)) == 0 ==> g(0) == cp""; };
The export assumes `(not (let ((.cse0 (g 0))) (=> (= (div (str.len .cse0) 2) 0) (= "" .cse0))))`, which is satisfiable with (g 0) = "x". The check is valid in Core.

Affected checks (strata verify says unknown on all of them):
- e_f67636e919 [spurious]
- e_4231e867fd [gZero]: axiom lenZero `cpstr.len(mk(0)) == 0` should force mk(0) == cp"".
- e_ecec8025f5 [Vfail]: axiom vac `cpstr.len(mk(0)) == 0 && mk(0) != cp""` is contradictory in Core, so every check holds; in the export it is satisfiable.
- e_6c27636733 [inBody], [post]: `cpstr.to_code(g()) < 1114112` holds in Core. In the export the 2-char decoding of an unconstrained g() can reach ≥ 1114112.
Presumably the same applies to u8String/u16String values from functions or constants (`(re.* (re.range "\u{0}" "\u{ff}"))` is missing), and to cpString elements of sequences, maps and datatype fields. Please check.
Suggested fix: emit the well-formedness predicate as an axiom for every function result and constant of an encoded string type, e.g. `(forall ((n Int)) (wf (g n)))` with a pattern on `(g n)`, as for parameters.

Question, not a bug report yet: the `StringsToSmt.Abs.N` functions (e.g. e_6189dc36c3 for cpstr.to_int, e_d997addd91 [litOffSmt] for a cast of an unrepresentable literal) and `StringsToSmt.CastU8Off` are uninterpreted, and the edges that use them carry no `abstraction` field. Ultimate therefore reports a counterexample through them as a violation, not as "unable to prove". Is an Abs value an arbitrary but fixed value by Core's semantics, so that the counterexample is real? Or is it an over-approximation that should be marked `abstraction`?
Logs: /home/max/.claude/jobs/94217fac/tmp/logs/<id>.log; strata verify outputs: /home/max/.claude/jobs/94217fac/tmp/sv/<id>.txt.
```
