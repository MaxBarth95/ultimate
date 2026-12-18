#!/bin/bash
# Step 7 evaluation: Strata's Core programs through strataToBoogie + Automizer, and through `strata verify`.
#
# Usage: run.sh <strataToBoogie> <UAutomizer-linux dir> <strata CLI> <Strata checkout> <work dir> [run.py options]
#   e.g. run.sh trunk/source/StrataToBoogie/.lake/build/bin/strataToBoogie releaseScripts/default/UAutomizer-linux \
#               ~/Strata-CLI/.lake/build/bin/strata ~/Strata /tmp/step7
#
# The Automizer directory goes first on PATH, so both Automizer and `strata verify --solver z3` use its bundled z3
# (4.15.4). Automizer runs with the regression folder's AutomizerBpl.xml/.epf and a 60 s toolchain timeout
# (hard kill at 90 s), 4 runs at a time, each with its own -data and config copy. `strata verify` gets 60 s.
# Results: <work dir>/results.csv (one row per distinct program); logs in <work dir>/logs.
# Each stage is skipped when its CSV exists in <work dir> (see run.py), so an interrupted run can be resumed.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 5 ] || { sed -n '2,12p' "$0"; exit 2; }
exporter=$(realpath "$1"); ult=$(realpath "$2"); strata=$(realpath "$3"); src=$(realpath "$4"); work=$5; shift 5
regdir=$(realpath "$here/../../../trunk/examples/programs/regression/strata")
export PATH="$ult:$(dirname "$exporter"):$PATH"
exec python3 -I "$here/run.py" --exporter "$exporter" --automizer "$ult" --strata "$strata" --strata-src "$src" \
  --regdir "$regdir" --work "$work" "$@"
