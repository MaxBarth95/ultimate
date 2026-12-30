# Strategy of Ultimate for CVL: results (2026-12-30)

Decision (Max): choose the strategy that proves what Certora cannot, that is, rules about loops with any number of iterations.
**`BADGER`**, in its own settings file `cvl-Reach-Automizer_Default.epf`. Until now, CVL used `WOLF` from `strata-Reach-Automizer_Default.epf`: a strategy for
bit-vectors, which stays right for Strata. The exported CVL files have integers.

Same machine, under load from other work, so times are only good for comparing.

| Rules (time limit) | | WOLF | BADGER | SIFA_TAIPAN |
|---|---|---|---|---|
| Loops: `loops/L.sol`, `M.sol`, 45 rules (45 s) | decided | 35 | 40 | 35 |
| Loop-free, earlier evaluations, 45 rules (60 s) | decided | 29 | 31 | - |
| Certora's official examples, 22 rules, 12 quantified (45 s) | decided | 18 | 15 | - |

- No wrong verdict with any of them.
- **Loops:** of the 5 correct rules that were open, BADGER proves `nestedOk`, `skipOk` and `twiceOk` in time. `payOk`, which WOLF proves in 17 s, takes 99 s.
- **Loop-free:** nothing is lost, two rules are gained.
- **Price, quantified rules:** 3 that WOLF proves in 26-38 s. With more time, BADGER proves 2 of them in about 150 s; the third is still open after 200 s.
- SIFA_TAIPAN alone proves `storeOk` and `storeTwiceOk` as exported, but it crashes on files with hash functions ("No corresponding IProgramFunction").
- Weaker on the 5 open rules: CAMEL, PENGUIN and MAMMOTH prove only `twiceOk`; ACCELERATED_INTERPOLATION and the sequential loop with k-induction,
  also with abduction, prove none.

## Where the wrap-around comes from
1. **The Solidity compiler.** It checks `i++` for overflow, but not in a `for` loop with a condition `i < n`: there it uses `increment_wrapping`, as `i < n` rules
   an overflow out (seen in the IR of solc 0.8.39). The fact that justifies it is not written down anywhere.
2. **Certora** reads the bytecode, which has the EVM instruction ADD, and keeps it as `Add`, which wraps around. It turns additions into exact ones where it
   can bound the values, as for `total++`, but not here: this needs i < n, not just a range for i.
3. **Our exporter** has integers, so `WordEncoding.add` writes the wrap-around out as the `ite`. This is correct, just harder than necessary.

## Why the loops were hard
1. **Strategy.** With WOLF, no interpolant of `storeOk` was inductive (0 of 741 checks): it proves 1, 2, 4, 9, 19, ... iterations one by one.
2. **Wrap-around of the counter.** `i++` is exported as `ite(i+1 < 2^256, i+1, i+1-2^256)`. A hand-written loop is proved without this case, and not with it, even
   for small numbers. The size of 2^256 and the range assumptions do no harm. In `storeOk` the case is impossible, since i < n.
   With the case removed by hand, BADGER also proves `storeOk` and `storeTwiceOk` (31 s and 42 s). So the exporter could leave it out where it can show this.

## The exporter leaves out impossible wrap-arounds (2026-12-30)
`BelowMaximum` in the fork: if `x < y` holds for two words, then x is less than the maximum, and `x + 1` is written without the `ite`. This is forgotten when
x is assigned, where ways without the comparison join, and at the start of each round of a loop. Everywhere else the wrap-around stays.

| 45 loop rules, BADGER | before (45 s) | after (60 s) |
|---|---|---|
| decided | 40 | 43 |

- New: `storeOk` 26 s, `storeTwiceOk` 35 s, `skipOk` 28 s. Open: `payOk` (timeout), `fillBad` (unknown). No wrong verdict.
- `loops/W.sol`, `w.spec`: 6 programs that do wrap around near a comparison are refuted, 1 that cannot is proved.
- `loops/exact.py` turns an exported file into one that asks whether the new sums stay below 2^256. Proved for 22 of the 24 loop rules with such sums. The other two
  (`storeOk`, `storeTwiceOk`) time out; there the guard stands directly before the sum, and the same functions are proved for `storeBad`, `storeTwiceBad`.
- In the loop files, only these `ite`s changed. In 6 loop-free contracts none was dropped; the files of the reachable mode are identical.
