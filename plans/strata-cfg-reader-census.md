# Census of the CFG route (step A0 of `strata-limitations.md`)

What `StrataCfgReader` rejects on Strata's corpus, against what the Boogie route rejects (`StrataCoreParser`, step 15
of `docs/strata-frontend/census.md` on branch `strata-lambdas`). It gives the CFG column of the rating table in
`strata-limitations.md` and the order of its steps A3 and A4.

## Method

- **Programs:** the 2,631 corpus programs that pass `strata verify --type-check` (Strata `f4cb73261`), with
  `--heap-api on` where needed. These are the programs of the comparison of 2026-12-20.
- **Exports:** Strata-fork `cfg-export` at `d6138393` (`strataLaurel coreToCfg`), as rewritten by the writer
  session on 2026-12-20 at 20:04, and snapshotted before this run. 2,599 export, and 32 are exit 1:
  - 22 fail one of Strata's passes, as on the Boogie route;
  - 8 use a label with a prefix that Strata reserves (`$__callElimPre_`, `$__callElimAssume_`), which the CFG
    pipeline's call elimination refuses;
  - 2 need polymorphic recursion.
- **Reader:** branch `strata-limitations` at `9c2c58fc05`, which is `strata-cfg-reader` at that commit. Full build;
  all 70 product jars are identical to the target jars. The toolchain only reads (reader and block encoding), with
  `strata-Reach-Automizer_Default.epf`, 4 at a time.
- **Rerun:** `strata-cfg-census/census.py run <UAutomizer-linux> <work> 4`, then
  `census.py analyze <work> <strata-lambdas>/docs/strata-frontend/eval/plugin_census.csv`. `<work>` holds
  `export.csv` (`id,set,cfg_exit`) and `json/<id>.cfg.json`. The per-program result is
  `strata-cfg-census/census.csv`.
- The comparison's `reader_census.py` counted a rejection only when a message line followed it. It missed 2
  rejections at `Line: -1` (a declaration, which has no range). `census.py` reads the result kinds instead.

## Results

| | Programs |
|---|---|
| accepted by the reader | **2,318 of 2,599 (89 %)**; Boogie route: 1,777 of 2,609 (68 %) |
| rejected | 281 |
| exit 1 in the writer | 32 |

The reader stops at the first construct it rejects:

| First cause | Programs | of them in the full set |
|---|---|---|
| strings (`String` sort or literal) | 148 | 19 |
| `cover` (format version 2) | 126 | 21 |
| regular expressions (`RegLan`) | 7 | 2 |

Every construct, from the text of the export:

| Feature | Programs that use it | Blocked only by it |
|---|---|---|
| strings | 170 | 102 |
| `cover` | 126 | 110 |
| regular expressions | 54 | 1 |

Combinations: `cover` 110, strings 102, strings and regular expressions 52, `cover` and strings 15, all three 1, regular
expressions 1.

- **Strings and regular expressions together unblock 155 programs** (A4); `cover` alone unblocks 110 (A3), 126 with
  strings as well. **So A4 comes before A3.**
- Of the accepted programs, 300 have an edge with `abstraction`, whose counterexamples are reported as unknown. 282
  have no error location: Strata's passes left nothing to check.

## Against the Boogie route

| Boogie route | CFG route | Programs |
|---|---|---|
| accepted | accepted | 1,769 |
| rejected | accepted | **549** |
| rejected | rejected | 281 |
| accepted | writer exit 1 | 8 (reserved labels, above) |
| rejected | writer exit 1 | 2 (polymorphic recursion) |
| Strata pass error | writer exit 1 | 22 |

The CFG route accepts every program the Boogie route accepts, except for the 8 with reserved labels. The 549 that
only it accepts use these features of the Boogie census:
- parametric types 166;
- sequences 103;
- datatype quantifiers that need a witness 102;
- symbolic `rec` applications 81;
- polymorphic procedures 69;
- strings 49;
- axioms after the first procedure 43;
- polymorphic functions 37;
- quantifiers over a function type 34;
- polymorphic lemmas 33;
- quantifiers over a type variable 31;
- sets 27;
- regular expressions 26;
- other map operations 18;
- `rec` values not computed 17;
- `cover` 2;
- `rec` without parameters 2;
- one other Strata operator.

This confirms the CFG column of the rating:
- **Sequences** pass: Strata's own encoding declares `Sequence` as a sort with uninterpreted functions and axioms,
  for example `(declare-sort Sequence 1)` and `$__mono#Sequence.length#int`.
- **Sets and map operations** pass, as arrays.
- **Polymorphism** passes: declared sorts, copies of functions, `par` datatypes. No program has a parametric
  `define-sort`.
- **`rec` functions and datatypes** pass: no export has `define-fun-rec`, so `rec` functions are declared, with their
  equations as axioms, and datatypes are native.
- **Strings**: 49 programs pass, because Strata's passes remove their strings (for example
  `stringsToSmt`, or strings only in unused declarations).

## Findings for the writer (reported to the session `strata-core-cfg-export`)

1. **Spurious-model markers are dropped (A1).** LambdaLift marks obligations that quantify over a function type with
   `assume [$__spuriousModels]: true`, and lemmas with `spuriousModelsField`. `abstractionOf` does not treat them as
   abstractions, so the export has a plain `assume true`. In the probes (`forall f : int -> int :: exists n ...`),
   z3 answers `unknown` or proves the assumption false, so no false UNSAFE was observed. But a reader may report such
   a counterexample as a violation, where `strata verify` says unknown.
2. **A `cover` in dead code is dropped: wrong verdict.** `e_c20daefc60` and `e_14bdd9887f` have `cover` after
   `exit b`. `strata verify` fails the cover; the export has no cover location (version 1), and Ultimate reports
   *All specifications hold*. These are the only two programs of the corpus whose cover the export loses; the
   Boogie route rejects them for `cover`.

## A1: after the writer's fix (Strata-fork `cfg-export` `6bb8c8c8`)

The writer session fixed both findings:
- an `assume [$__spuriousModels]` gets `abstraction`;
- a lemma with `spuriousModelsField` gets a first edge `true` with `abstraction`;
- an unreachable `cover` stays as a cover location without incoming edges.

Checked with the same reader build (`b2134cc38c`):
- **Probes** (`forall` and `exists` over `int -> int`, over a map of functions, and through a datatype field):
  SAFE where the assumption is refuted, unknown where it is not. No counterexample.
- **Reader census of the 50 changed exports:** only `e_c20daefc60` and `e_14bdd9887f` change: they are now rejected
  for `cover`, instead of the wrong SAFE. The other 48 stay accepted.
- **Verdicts of the 17 full-set programs among them** (old against new export, 60 s): unchanged except 3 that go from
  UNSAFE to unknown. These are `e_6df8726d02`, `e_cf4ca9f583` and `e_e1c9230fda`, each with the well-formedness
  lemma `*_body_calls_Int.SafeDiv_*` of a `rec` function.
  - `strata verify` (Strata-CLI and Strata-fork `6bb8c8c8`) fails exactly these checks, so the UNSAFE verdicts were
    right, and the export is now stricter than `strata verify`.
  - The function-typed variable (`r_fn`, the abstracted recursive call) is bound by a `forall` in the proved
    formula, so it has existential force on the error edge, and the counterexample is real.
  - This was reported to the writer session. It is sound either way.
- **4 programs give ERROR, before and after:** `e_297a493a36`, `e_9eb63d4fc9`, `e_dc5feee5ab`, `e_e26782b316`.
  The trace check fails with `SMTLIBException: ambiguous function declaration reference ... Nil`: the nullary
  constructor of a parametric datatype is parsed again without `(as Nil S)`. This is a gap in the reader's native
  datatypes (U7). It loses verdicts, but none is wrong.

## A1: rerun on the writer's `3541c52d` (lemma marks under outer `forall`s)

The writer moved the spurious-model check under a lemma's outer `forall`s, as `strata verify` opens them before
lambda lifting. 26 exports changed, lemma marks only. All 26 were run through Ultimate (60 s) and `strata verify`
(Strata-fork), and compared per check:
- `e_6df8726d02`, `e_cf4ca9f583` and `e_e1c9230fda` are UNSAFE again, on the checks `strata verify` fails.
- No SAFE where `strata verify` fails a check. The 4 ERRORs are A2b.
- Two counterexamples are on checks where `strata verify` says unknown; both are right:
  - `e_712624d94a`: `f(Cons(1, Nil())) == 1` is false, as `f` returns 0.
  - `e_21e10eea31`: the export carries Strata's own guarded definition of `f`, which allows `f(Nil()) != 0`.
- **Wrong UNSAFE, a writer bug that predates A1:** `e_18a5fd18e6` and `e_90ecdd1d4a`.
  - A mutual block `rec function a ... function b ...;` is exported with both `declare-fun`s but without the
    definitions: every graph has `axioms: []`. `a(4)` is unconstrained, and Ultimate reports a counterexample for
    `a(4) == 2`, which `strata verify` proves.
  - The exports `d6138393`, `47606`, `cc685` and `6bb8c8c8` are all the same. In `6bb8c8c8` the over-marked lemmas
    only hid it: those programs got unknown.

A corpus scan for mutual blocks that contain a `rec function` gives 49 programs, 40 of them accepted by the reader.
Over all 40 (Ultimate against `strata verify`, per check):
- **3 wrong UNSAFE:** `e_18a5fd18e6`, `e_90ecdd1d4a`, and `e_a439bea141` (`isEven` and `isOdd` over `int`; the
  asserts `even4`, `odd3`, `even3`, `odd4` pass in Strata).
- 11 SAFE, all with no failing check in Strata. The other counterexamples are all on failing checks.
- 5 timeouts.
- 9 ERRORs, all A2b (`Nil`, `PNil`, `LeafX`).

This was reported to the writer session, with two sound options: export the definitions, or put `abstraction` on the
obligations that use them. The 40 are rerun once its re-exports are ready. Lists: `mutrec_ids.txt` in this
session's scratchpad.

## A1: rerun on the writer's `083a1549` (recursive functions unfolded on values)

Rerun of 85 programs: the 40 mutual-block programs and the 49 exports that changed. Ultimate was compared with
`strata verify` check by check. This branch was rebased onto `strata-cfg-reader` `55ce6e3e4f` (cover v2, WOLF solver
choice by everything a trace check sends), with a full build and all 70 product jars checked against the target jars.
- **The 3 wrong UNSAFE are gone:** `e_a439bea141`, `e_18a5fd18e6` and `e_90ecdd1d4a`.
- Every counterexample is on a check that `strata verify` fails, or on a check it leaves unknown, and those were read
  by hand:
  - `e_712624d94a`: `R_false` is false.
  - `e_cb53538d52`: Strata refuses the CFG body, and `y == 3` at the assert.
  - `e_aeba4cd03f`: `f(x, z)` calls `g(z)` with `z` not smaller than `x`, so termination really fails.
  - `e_323b625528`: only the label differs (`qp_1` against `$__callElimAssert_qp_1`).
- **One verdict opposite to `strata verify`:** `e_6f75168fc9` (`CounterexampleAxiomGateTest`).
  - The program is `rec function sumTo ...; axiom [bad]: sumTo(3) == 7; lemma [lc]: 1 > 2`.
  - The export unfolds `sumTo(3)` inside the axiom, so the axiom becomes `false`, and Ultimate proves `lc`
    vacuously (SAFE).
  - `strata verify` does not unfold axioms and fails `lc`.
  - Mathematically there is no model, so SAFE is defensible. But the export is now stronger than `strata verify`.
    This was reported to the writer session.
- The 13 ERRORs of the old branch point (11 for `Nil`, `PNil` or `LeafX`, and 2 for datatypes sent to MathSAT) are
  gone on the rebased build, and all 13 agree with `strata verify`.
- **Writer `f24a1ca6`:** axioms are no longer unfolded, only goals and path conditions are, as in `strata verify`.
  `e_6f75168fc9` is the only changed export, and it is identical to its `3541c52d` version. Ultimate now reports
  `lc` violated, matching `strata verify`. No verdict among the 85 is opposite to `strata verify` any more.
