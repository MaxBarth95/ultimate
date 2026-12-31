using Coin as c;
methods { function paid() external returns (uint256) envfree; function Coin.balanceOf(address) external returns (uint256) envfree; }
ghost mathint got;
hook Sstore c.balanceOf[KEY address a] uint256 v (uint256 was) { if (a == currentContract) { got = got + v - was; } }

rule airdropPaysWhatItCounts(address[] to, uint256[] v) { env e; mathint p = paid(); mathint b = c.balanceOf(currentContract); airdrop(e, to, v);
    assert b - c.balanceOf(currentContract) <= paid() - p; }
rule airdropBadPays(address[] to, uint256[] v) { env e; mathint p = paid(); mathint b = c.balanceOf(currentContract); airdropBad(e, to, v);
    assert b - c.balanceOf(currentContract) <= paid() - p; }
rule ghostFollows(address[] to, uint256[] v) { env e; mathint g = got; mathint b = c.balanceOf(currentContract); airdrop(e, to, v);
    assert got - g == c.balanceOf(currentContract) - b; }
rule payoutPaysAtMost(address[] to, uint256 v) { env e; mathint p = paid(); mathint b = nativeBalances[currentContract]; payout(e, to, v);
    assert b - nativeBalances[currentContract] <= paid() - p; }
rule lenientPaysAtMost(address[] to, uint256 v) { env e; mathint p = paid(); mathint b = nativeBalances[currentContract]; lenient(e, to, v);
    assert b - nativeBalances[currentContract] <= paid() - p; }
