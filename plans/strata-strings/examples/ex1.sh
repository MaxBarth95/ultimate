#!/bin/bash
# ex1.sh <tool dir> <strategy epf name> <example file> [java args]: one Boogie example, log in ex4/<strategy>/<name>.log
J=/home/max/.claude/jobs/94217fac/tmp; tool=$1; st=$2; f=$3; shift 3
mkdir -p $J/ex4/$st; U=$tool T=${T:-300} $(dirname "$0")/../runbpl.sh $f $J/base0/$st.epf "$@" > $J/ex4/$st/$(basename $f .bpl).log 2>&1
