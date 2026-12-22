#!/bin/bash
# runbpl.sh <file.bpl> <epf> [java args]: Boogie through the scratch tool
J=/home/max/.claude/jobs/94217fac/tmp; U=${U:-$J/ua}; f=$1; epf=$2; shift 2
R=$(cd "$(dirname "$0")/../.." && pwd)
d=$J/slots/bpl$$; rm -rf $d; mkdir -p $d; cp -r $U/config $d/config
L=$(ls $U/plugins/org.eclipse.equinox.launcher_*.jar)
PATH=$U:$PATH timeout ${T:-120} java -Dosgi.configuration.area=$d/config/ -Xmx3G -Xss4m "$@" -jar $L -data $d/data -s $epf -tc $R/trunk/examples/toolchains/AutomizerBpl.xml -i $f 2>&1
rm -rf $d
