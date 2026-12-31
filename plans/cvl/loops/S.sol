// SPDX-License-Identifier: LGPL-3.0-or-later
pragma solidity ^0.8.0;
// By hand: what "requireInvariant" in a hook would do in a loop that is kept, see ../require-invariant-design.md. old and oldLen stand for the
// storage at the start of the rule; s.spec does not say that they are equal to it, this was added to the exported files.
contract S {
    mapping(uint256 => uint256) price; mapping(uint256 => uint256) old; uint256 len; uint256 oldLen;
    function getPrice(uint256 i) external view returns (uint256) { return price[i]; }
    function getOld(uint256 i) external view returns (uint256) { return old[i]; }
    function getLen() external view returns (uint256) { return len; }
    function getOldLen() external view returns (uint256) { return oldLen; }
    // positive(i): price[i] >= 1, before each read of price
    function sum(uint256 n) external view returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) { require(old[i] >= 1); r += price[i]; }
    }
    // counts the reads of a value above 0
    function count(uint256 n) external view returns (uint256 r) {
        for (uint256 i = 0; i < n; i++) { require(old[i] >= 1); if (price[i] > 0) r++; }
    }
    // round 1 sets price[k] to 0; later rounds read it: it was positive at the start only
    function zeroes(uint256 n, uint256 k) external returns (bool all) {
        all = true;
        for (uint256 i = 0; i < n; i++) { require(old[k] >= 1); if (price[k] == 0) all = false; price[k] = 0; }
    }
    // did two rounds read different places?
    function moves(uint256 n) external view returns (bool two) {
        uint256 last = 0;
        for (uint256 i = 0; i < n; i++) { require(old[i] >= 1); if (i != last && price[i] > 0) two = true; last = i; }
    }
    function sorted(uint256 j) internal view { require(!(oldLen > 0 && j < oldLen - 1) || old[j] <= old[j + 1]); }
    // SortedArray.remove
    function remove(uint256 index) external {
        require(index < len);
        for (uint256 i = index; i < len - 1; i++) { sorted(i + 1); sorted(i); price[i] = price[i + 1]; }
        len--;
    }
}
