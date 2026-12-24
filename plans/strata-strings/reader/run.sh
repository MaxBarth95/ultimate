#!/bin/bash
# run.sh <deployment dir> <settings name, e.g. Strings> <cfg.json file> <log dir> [timeout s] [java args...]
# One Automizer run with config/strata-Reach-Automizer_<settings>.epf and the toolchain AutomizerStrata.xml;
# the log goes to <log dir>/<file name>.log, its last line is the exit code. Solvers come from the deployment dir.
U=$1; S=$2; f=$3; out=$4; to=${5:-600}; shift 5 2>/dev/null || shift $#
n=$(basename "$f" .cfg.json); mkdir -p "$out"
d=$(mktemp -d); cp -r "$U/config" "$d/config"
L=$(ls "$U"/plugins/org.eclipse.equinox.launcher_*.jar)
PATH=$U:$PATH timeout "$to" java -Dosgi.configuration.area="$d/config/" -Xmx3G -Xss4m "$@" -jar "$L" -data "$d/data" \
  -s "$U/config/strata-Reach-Automizer_$S.epf" -tc "$U/config/AutomizerStrata.xml" -i "$f" > "$out/$n.log" 2>&1
echo "exit $?" >> "$out/$n.log"
rm -rf "$d"
