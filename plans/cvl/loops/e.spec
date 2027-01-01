// facts about each element of an array after a loop; the names end in the expected answer, written down before the runs
methods {
    function fill(uint256, bool) external envfree;
    function clearDown(bool) external envfree;
    function copy(bool) external envfree;
    function grant(address, uint256, bool) external envfree;
    function fillFrom(uint256, uint256) external envfree;
    function fillEven(uint256) external envfree;
}

rule fillOk(uint256 v, uint256 k) { require k < currentContract.a.length; fill(v, false); assert currentContract.a[k] == v; }
rule fillBad(uint256 v, uint256 k) { require k < currentContract.a.length; fill(v, true); assert currentContract.a[k] == v; }
rule clearDownOk(uint256 k) { require k < currentContract.a.length; clearDown(false); assert currentContract.a[k] == 0; }
rule clearDownBad(uint256 k) { require k < currentContract.a.length; clearDown(true); assert currentContract.a[k] == 0; }
rule copyOk(uint256 k) { require k < currentContract.b.length; copy(false); assert currentContract.a[k] == currentContract.b[k]; }
rule copyBad(uint256 k) { require k < currentContract.b.length; copy(true); assert currentContract.a[k] == currentContract.b[k]; }
rule grantOk(address w, uint256 v, uint256 k) { require k < currentContract.grants[w].length; grant(w, v, false); assert currentContract.grants[w][k] == v; }
rule grantBad(address w, uint256 v, uint256 k) { require k < currentContract.grants[w].length; grant(w, v, true); assert currentContract.grants[w][k] == v; }
// the array of somebody else stays as it is
rule grantOthersOk(address w, address o, uint256 v, uint256 k) {
    require o != w && k < currentContract.grants[o].length; uint256 before = currentContract.grants[o][k];
    grant(w, v, false); assert currentContract.grants[o][k] == before;
}
rule fillFromOk(uint256 f, uint256 v, uint256 k) { require f <= k && k < currentContract.a.length; fillFrom(f, v); assert currentContract.a[k] == v; }
rule fillFromBad(uint256 f, uint256 v, uint256 k) { require k >= 5 && k < currentContract.a.length; fillFrom(f, v); assert currentContract.a[k] == v; }
// what is before the start is not touched
rule fillFromKeepsOk(uint256 f, uint256 v, uint256 k) {
    require k < f && k < currentContract.a.length; uint256 before = currentContract.a[k]; fillFrom(f, v); assert currentContract.a[k] == before;
}
rule fillEvenOk(uint256 v, uint256 k) { require k % 2 == 0 && k < currentContract.a.length; fillEven(v); assert currentContract.a[k] == v; }
rule fillEvenBad(uint256 v, uint256 k) { require k >= 9 && k < currentContract.a.length; fillEven(v); assert currentContract.a[k] == v; }
