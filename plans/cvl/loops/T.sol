// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// Payments as they are usually written, see ../calls-in-loops-design.md.

interface IERC20 { function transfer(address to, uint256 v) external returns (bool); function balanceOf(address a) external view returns (uint256); }

contract Coin is IERC20 {
    mapping(address => uint256) public balanceOf;
    event Transfer(address indexed from, address indexed to, uint256 v);
    function transfer(address to, uint256 v) external returns (bool) {
        require(balanceOf[msg.sender] >= v);
        balanceOf[msg.sender] -= v; balanceOf[to] += v;
        emit Transfer(msg.sender, to, v);
        return true;
    }
}

contract T {
    IERC20 coin;
    uint256 public paid;
    event Paid(address to, uint256 v);

    function airdrop(address[] calldata to, uint256[] calldata v) external {
        for (uint256 i = 0; i < to.length; i++) { require(coin.transfer(to[i], v[i])); paid += v[i]; emit Paid(to[i], v[i]); }
    }
    // forgets to count from the fifth payment on
    function airdropBad(address[] calldata to, uint256[] calldata v) external {
        for (uint256 i = 0; i < to.length; i++) { require(coin.transfer(to[i], v[i])); if (i < 4) paid += v[i]; }
    }
    function payout(address payable[] calldata to, uint256 v) external {
        for (uint256 i = 0; i < to.length; i++) { paid += v; (bool ok, ) = to[i].call{value: v}(""); require(ok); }
    }
    // counts only what arrived
    function lenient(address payable[] calldata to, uint256 v) external {
        for (uint256 i = 0; i < to.length; i++) { if (to[i].send(v)) paid += v; }
    }
}
