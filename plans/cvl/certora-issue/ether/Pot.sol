// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Pot {
    uint256 public touched;

    constructor() payable { require(msg.value >= 100); }

    function touch() external { touched = 1; }

    // anyone can take all the ether
    function take(uint256 amount) external {
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok);
    }
}

// The same, but take() also writes to storage.
contract PotControl {
    uint256 public touched;
    uint256 public taken;

    constructor() payable { require(msg.value >= 100); }

    function touch() external { touched = 1; }

    function take(uint256 amount) external {
        taken = 1;
        (bool ok, ) = msg.sender.call{value: amount}("");
        require(ok);
    }
}
