#!/bin/bash
# run1.sh <id> [timeout] [extra java args] : full Automizer on one cfg export with the probe deployment
J=/home/max/.claude/jobs/94217fac/tmp; U=$J/ua; id=$1; to=${2:-120}; shift; shift
d=$J/slots/$id; rm -rf $d; mkdir -p $d; cp -r $U/config $d/config
L=$(ls $U/plugins/org.eclipse.equinox.launcher_*.jar)
mkdir -p $J/logs
PATH=$U:$PATH timeout $to java -Dosgi.configuration.area=$d/config/ -Xmx3G -Xss4m "$@" -jar $L -data $d/data \
  -s $U/config/strata-Reach-Automizer_Default.epf -tc $U/config/AutomizerStrata.xml \
  -i /tmp/claude-1000/s/371335956115/scratchpad/s10/out/$id.cfg.json > $J/logs/$id.log 2>&1
echo "exit $?" >> $J/logs/$id.log
rm -rf $d
