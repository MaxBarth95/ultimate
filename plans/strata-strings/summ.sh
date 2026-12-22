#!/bin/bash
J=/home/max/.claude/jobs/94217fac/tmp
for i in "$@"; do r=$(grep -h -E '^\s+- [A-Za-z]+Result' $J/logs/$i.log | sed 's/^\s*- //' | cut -c1-150 | sort | uniq -c | tr '\n' ';'); echo "$i | $r $(tail -1 $J/logs/$i.log)"; done
