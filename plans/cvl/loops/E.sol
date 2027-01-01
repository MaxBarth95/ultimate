// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// loops that write an array element by element, see e.spec; `bug` leaves out the element with index 5
contract E {
    uint256[] public a;
    uint256[] public b;
    mapping(address => uint256[]) public grants;

    function fill(uint256 v, bool bug) external {
        for (uint256 i = 0; i < a.length; i++) if (!bug || i != 5) a[i] = v;
    }

    function clearDown(bool bug) external {
        for (uint256 i = a.length; i > 0; i--) if (!bug || i != 6) a[i - 1] = 0;
    }

    function copy(bool bug) external {
        for (uint256 i = 0; i < b.length; i++) if (!bug || i != 5) a[i] = b[i];
    }

    function grant(address who, uint256 v, bool bug) external {
        for (uint256 i = 0; i < grants[who].length; i++) if (!bug || i != 5) grants[who][i] = v;
    }

    // only the elements from `from` on
    function fillFrom(uint256 from, uint256 v) external {
        for (uint256 i = from; i < a.length; i++) a[i] = v;
    }

    // every second element
    function fillEven(uint256 v) external {
        for (uint256 i = 0; i < a.length; i += 2) a[i] = v;
    }
}
