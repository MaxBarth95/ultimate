methods {
    function count() external returns (uint256) envfree;
}

rule addAdds(uint256 n) {
    env e;
    mathint before = count();
    add(e, n);
    assert count() == before + n;
}

rule addIsSmall(uint256 n) {
    env e;
    mathint before = count();
    add(e, n);
    assert count() < before + 100;
}

rule addAllGrows(uint256[] ns) {
    env e;
    mathint before = count();
    addAll(e, ns);
    assert count() >= before;
}

rule noteKeepsCount(string text) {
    env e;
    mathint before = count();
    note(e, text);
    assert count() == before;
}

rule callKeepsBalance(address o) {
    env e;
    mathint before = nativeBalances[currentContract];
    call(e, o);
    assert nativeBalances[currentContract] == before;
}

rule addCanAdd(uint256 n) {
    env e;
    mathint before = count();
    add(e, n);
    satisfy count() == before + 100;
}
