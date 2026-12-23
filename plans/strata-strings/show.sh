#!/bin/bash
# show.sh <id> <label>: source, strata verdict, Ultimate counterexample for one check
J=/home/max/.claude/jobs/94217fac/tmp; id=$1; lab=$2
p=$(grep "^$id," /tmp/claude-1000/s/627712271760/scratchpad/compare/in/corpus.csv | cut -d, -f4)
echo "################ $id [$lab]  ($p)"
grep -v '^\s*$' $p | grep -v '^\s*//' | head -${3:-40}
grep "\[$lab\]" $J/sv/$id.txt
awk -v l="[$lab])" 'index($0,"CounterExampleResult")&&index($0,l){f=1} f&&/Formula|VAL/{print substr($0,1,330)} f&&/CFG has/{exit}' $J/logs/$id.log
