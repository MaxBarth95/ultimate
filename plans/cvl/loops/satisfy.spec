methods {
    function count(uint256) external returns (uint256) envfree;
    function stop(uint256) external returns (uint256) envfree;
}
// names say whether the state can be reached; the first one only after 5 iterations
rule reachable(uint256 n) { satisfy count(n) == 5; }
rule unreachable(uint256 n) { satisfy stop(n) == 8; }
