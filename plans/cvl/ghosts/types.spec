// the values of ghosts, and of storage that the spec reads directly, are in the range of their type
using T as t;
ghost uint8 small; ghost int8 signed; ghost address who; ghost bytes4 bytesFour;
ghost mapping(uint256 => uint8) grade;
ghost mapping(address => mapping(uint256 => address)) owners;
rule ghostsOk() { assert small <= 255 && signed >= -128 && signed <= 127; }
rule ghostsBad() { assert small <= 254; }
rule signedBad() { assert signed != -128; }
rule addressOk() { assert to_mathint(who) < 2^160; }
rule mapsOk(uint256 i, address a) { assert grade[i] <= 255 && to_mathint(owners[a][i]) < 2^160; }
rule mapsBad(uint256 i) { assert grade[i] < 255; }
rule allOk() { assert forall uint256 i. grade[i] <= 255; }
rule allBad() { assert forall uint256 i. grade[i] <= 254; }
rule storageOk(uint256 i) { assert t.level <= 255 && t.grades[i] <= 255 && t.shift >= -128; }
rule storageBad() { assert t.level <= 254; }
rule storageSignedBad() { assert t.shift >= -127; }
rule afterOk(uint8 l, int8 s, uint256 i) { env e; set(e, l, s, i); assert t.level == l && t.shift == s && t.grades[i] == l; }
