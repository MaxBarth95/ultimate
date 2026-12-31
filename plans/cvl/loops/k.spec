methods { function total() external returns (uint256) envfree; function b() external returns (uint256) envfree;
  function cell(uint256) external returns (uint256) envfree; }

// store: the old value, the new one, and how often
ghost mathint writes; ghost mathint seen; ghost bool inOrder;
hook Sstore total uint256 v (uint256 was) { inOrder = inOrder && was == seen; seen = v; writes = writes + 1; }
rule seenOk(uint256 n) { env e; require seen == total(); store(e, n); assert seen == total(); }
rule orderOk(uint256 n) { env e; require inOrder && seen == total(); store(e, n); assert inOrder; }
rule writesBad(uint256 n) { env e; require writes == 0; store(e, n); assert writes != 5; }
rule twiceBad(uint256 n, uint256 m) { env e; require writes == 0; store(e, n); store(e, m); assert writes != 5; }

// fill: a copy of the array
ghost mapping(uint256 => uint256) copy;
ghost step(uint256) returns uint256; // not used, but saved with all ghosts whenever a hook writes one
hook Sstore a[INDEX uint256 i] uint256 v { copy[i] = v; }
rule copyOk(uint256 n, uint256 v, uint256 k) { env e; require cell(k) == copy[k]; fill(e, n, v); assert cell(k) == copy[k]; }
rule copyBad(uint256 n, uint256 v, uint256 k) { env e; require copy[k] != v; fill(e, n, v); assert copy[k] != v || k != 4; }

// read: a hook on reading, with an assumption in it, a ghost with an axiom, and one with a small type
ghost mathint reads { axiom reads >= 0; }
ghost uint8 small;
hook Sload uint256 v b { require v < 100; reads = reads + 1; small = require_uint8(v); }
rule readsOk(uint256 n) { env e; read(e, n); assert reads >= 0 && small <= 255; }
rule readsBad(uint256 n) { env e; require reads == 0; read(e, n); assert reads != 5; }

// nested
ghost mathint inner; ghost mathint lastInner;
hook Sstore c uint256 v { inner = inner + 1; lastInner = v; }
rule nestedOk(uint256 n, uint256 m) { env e; require lastInner == 0; nested(e, n, m); assert lastInner == 0 || lastInner < m; }
rule nestedBad(uint256 n, uint256 m) { env e; require inner == 0; nested(e, n, m); assert inner != 6 || n != 3; }

// a loop with break
ghost mathint lastStop;
hook Sstore d uint256 v { lastStop = v; }
rule stopOk(uint256 n, uint256 k) { env e; require lastStop == 0; stop(e, n, k); assert lastStop <= k; }
rule stopBad(uint256 n, uint256 k) { env e; require lastStop == 0; stop(e, n, k); assert lastStop != k || k != 4; }

// a revert in the loop undoes what the hooks did in all rounds
ghost mathint changes;
hook Sstore e uint256 v { changes = changes + 1; }
rule revertOk(uint256 n, uint256 k) { env e; require changes == 7; checked@withrevert(e, n, k); assert lastReverted => changes == 7; }
rule revertBad(uint256 n, uint256 k) { env e; require changes == 7; checked@withrevert(e, n, k); assert lastReverted || changes < 11; }

// must not be proved: the value of `any` is a new one in each round
ghost mathint guesses; ghost mathint first; ghost mathint last;
hook Sstore f uint256 v { mathint any; if (guesses == 0) { first = any; } last = any; guesses = guesses + 1; }
rule guessBad(uint256 n) { env e; require guesses == 0 && first == last; guess(e, n); assert first == last; }
rule guessOnceOk() { env e; require guesses == 0 && first == last; guess(e, 1); assert first == last; }

// must not be proved: a value moves on by one ghost in each round
ghost mathint one; ghost mathint two; ghost mathint three;
hook Sstore g uint256 v { three = two; two = one; one = v + 1; }
rule lagBad(uint256 n) { env e; require one == 0 && two == 0 && three == 0; lag(e, n); assert three == 0; }

// must not be proved: a ghost that the loop only reads, and that changes after it
ghost mathint bound; ghost mathint boundInLoop;
hook Sstore h uint256 v { boundInLoop = bound; }
hook Sstore limit uint256 v { bound = v; }
rule lateOk(uint256 n) { env e; require bound == 3 && boundInLoop == 3; late(e, n); assert boundInLoop == 3 && bound == 5; }
rule lateBad(uint256 n) { env e; require bound == 3 && boundInLoop == 0; late(e, n); assert boundInLoop == 0; }
