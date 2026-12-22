#!/bin/bash
# runbpl.sh <file.bpl> <epf> [java args]: Boogie through the scratch tool
J=/home/max/.claude/jobs/94217fac/tmp; U=$J/ua; f=$1; epf=$2; shift 2
d=$J/slots/bpl$$; rm -rf $d; mkdir -p $d; cp -r $U/config $d/config
L=$(ls $U/plugins/org.eclipse.equinox.launcher_*.jar)
PATH=$U:$PATH timeout 120 java -Dosgi.configuration.area=$d/config/ -Xmx3G -Xss4m "$@" -jar $L -data $d/data -s $epf -tc $J/bpl/tc.xml -i $f 2>&1
rm -rf $d
