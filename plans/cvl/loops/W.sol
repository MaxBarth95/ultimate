// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;

// additions that do wrap around, although a comparison is near: the exporter must not leave this case out
contract W {
    function plain(uint256 x) external pure returns (uint256) { unchecked { return x + 1; } }

    function wrongWay(uint256 x, uint256 n) external pure returns (uint256) { unchecked { if (x > n) return x + 1; return 1; } }

    function equal(uint256 x, uint256 n) external pure returns (uint256) { unchecked { if (x <= n) return x + 1; return 1; } }

    function twice(uint256 x, uint256 n) external pure returns (uint256) { unchecked { if (x < n) { x++; x++; return x; } return 1; } }

    function onePath(uint256 x, uint256 n, bool b) external pure returns (uint256) {
        unchecked { if (b) { if (x >= n) return 1; } return x + 1; }
    }

    // i is compared before the loop, not in it
    function round(uint256 i, uint256 n, uint256 m) external pure returns (uint256) {
        unchecked { if (i >= n) return 1; for (uint256 k = 0; k < m; k++) i++; return i; }
    }

    function below(uint256 x, uint256 n) external pure returns (uint256) { unchecked { if (x < n) return x + 1; return 1; } }
}
