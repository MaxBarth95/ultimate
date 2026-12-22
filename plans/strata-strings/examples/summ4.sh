#!/bin/bash
# summ4.sh <strategy>: verdict per example against its //# marker
J=/home/max/.claude/jobs/94217fac/tmp; E=/home/max/Documents/GIT/ultimate-fork/ultimate-strata-strings/trunk/examples/programs/strings
for f in $E/*.bpl; do n=$(basename $f .bpl); l=$J/ex4/$1/$n.log; exp=$(head -1 $f | sed 's|//#||')
 r=$(grep -o 'RESULT: Ultimate proved your program to be correct\|RESULT: Ultimate proved your program to be incorrect\|RESULT: .*' $l | head -1 | sed 's/RESULT: Ultimate proved your program to be correct.*/Safe/;s/RESULT: Ultimate proved your program to be incorrect.*/Unsafe/')
 e=$(grep -h -o 'ExceptionOrErrorResult: .\{0,150\}' $l | head -1); tc=$(grep -o 'Using trace check IpTcStrategyModule[A-Za-z0-9]*' $l | sed 's/Using trace check IpTcStrategyModule//' | sort | uniq -c | tr -s ' ' | tr '\n' ' ')
 printf '%-22s exp %-7s got %-40s %s %s\n' "$n" "$exp" "$r" "[$tc]" "$e"; done
