// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// By hand: what loops with calls would do once the called code is in them, see ../calls-in-loops-design.md.
contract C {
    mapping(address => uint256) bal;      // the balances of a token, or the ether of all accounts
    mapping(uint256 => uint256) answer;   // answer[i]: what the unknown contract returns in round i
    uint256 public sent; uint256 public other;
    function balOf(address a) external view returns (uint256) { return bal[a]; }
    function move(address from, address to, uint256 v) internal { bal[from] -= v; unchecked { bal[to] += v; } }
    // for (i ..) to.transfer(1)
    function payOne(address to, uint256 n) external { require(to != address(this)); for (uint256 i = 0; i < n; i++) move(address(this), to, 1); }
    // for (i ..) token.transfer(to[i], amount[i])
    function payAll(address[] calldata to, uint256[] calldata amount) external {
        uint256 s = sent;
        for (uint256 i = 0; i < to.length; i++) { require(to[i] != address(this)); move(address(this), to[i], amount[i]); s += amount[i]; }
        sent = s;
    }
    // for (i ..) other = o.ask();
    function ask(uint256 n) external { for (uint256 i = 0; i < n; i++) { uint256 x = answer[i]; if (x > other) other = x; } }
    // did the unknown contract give two different answers?
    function differs(uint256 n) external view returns (bool two) { uint256 last = answer[0]; for (uint256 i = 0; i < n; i++) { if (answer[i] != last) two = true; last = answer[i]; } }
}
