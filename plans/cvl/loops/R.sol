// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// Loops that call other contracts, see ../calls-in-loops-design.md.

interface Ask { function ask(uint256 x) external returns (uint256); }

contract Token {
    mapping(address => uint256) public balanceOf;
    uint256 public calls;
    uint256 public limit;
    function transfer(address to, uint256 v) external returns (bool) {
        balanceOf[msg.sender] -= v;
        unchecked { balanceOf[to] += v; }
        calls++;
        return true;
    }
    function tick() external { calls++; }
    // reads its memory before it writes it
    function dirty() external returns (uint256 r) { assembly { r := mload(0x200) mstore(0x200, 7) } }
    // changes the state, and then fails for odd numbers
    function odd(uint256 i) external { calls++; require(i % 2 == 0); }
    // a loop of its own
    function many(uint256 n) external { for (uint256 i = 0; i < n; i++) calls++; }
}

contract R {
    Token token;
    uint256 public best;
    uint256 public seen;
    uint256 public mode;

    function pay(address to, uint256 n) external { for (uint256 i = 0; i < n; i++) token.transfer(to, 1); }
    function tick(uint256 n) external { for (uint256 i = 0; i < n; i++) token.tick(); }
    function dirty(uint256 n) external returns (uint256 r) { for (uint256 i = 0; i < n; i++) r += token.dirty(); }
    function send(address payable to, uint256 n) external { for (uint256 i = 0; i < n; i++) to.transfer(1); }
    function ask(Ask o, uint256 n) external { for (uint256 i = 0; i < n; i++) { uint256 x = o.ask(i); if (x > best) best = x; } }
    // whether two rounds got different answers
    function differ(Ask o, uint256 n) external returns (bool d) {
        uint256 last;
        for (uint256 i = 0; i < n; i++) { uint256 x = o.ask(1); if (i > 0 && x != last) d = true; last = x; }
    }
    // the state of the round is undone, and that of the rounds before is kept
    function tries(uint256 n) external { for (uint256 i = 0; i < n; i++) { try token.odd(1) { } catch { } token.tick(); } }
    function low(uint256 n) external returns (uint256 f) {
        for (uint256 i = 0; i < n; i++) { (bool ok, ) = address(token).call(abi.encodeCall(Token.odd, (1))); if (!ok) f++; }
    }
    function nested(uint256 n, uint256 m) external { for (uint256 i = 0; i < n; i++) for (uint256 j = 0; j < m; j++) token.tick(); }
    function inner(uint256 n, uint256 m) external { for (uint256 i = 0; i < n; i++) token.many(m); }
    function around(uint256 n) external { token.tick(); for (uint256 i = 0; i < n; i++) token.tick(); token.tick(); }
    // the state of the caller before the loop does not hold in later rounds
    function own(Ask o, uint256 n) external { mode = 1; for (uint256 i = 0; i < n; i++) { if (mode != 1) seen = 1; o.ask(i); } }
    function make(uint256 n) external { for (uint256 i = 0; i < n; i++) new Token(); }
}
