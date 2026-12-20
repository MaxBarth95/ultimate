#!/bin/bash
# Other languages through Strata into Ultimate (docs/strata-frontend/python.md): Python via Strata-Python and Laurel
# via Strata-CLI, each to Strata Core, then strataToBoogie + Automizer. See frontends.py for the stages.
#
# Usage: frontends.sh <strataToBoogie> <UAutomizer-linux dir> <Strata-CLI strata> <Strata-Python dir> <venv python>
#                     <work dir> [frontends.py options, e.g. --list programs.txt or --program python:x.py]
#   <Strata-Python dir> is a built Strata-Python checkout (lake build pyAnalyzeLaurel); <venv python> a Python with
#   its strata and strata_python packages installed.
# The empty programs in frontends/empty give each front end's prelude for the pruning experiment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 6 ] || { sed -n '2,10p' "$0"; exit 2; }
exporter=$(realpath "$1"); ult=$(realpath "$2"); strata=$(realpath "$3"); py=$(realpath "$4"); python=$5; work=$6
shift 6
regdir=$(realpath "$here/../../../trunk/examples/programs/regression/strata")
export PATH="$ult:$(dirname "$exporter"):$PATH"
exec python3 -I "$here/frontends.py" --exporter "$exporter" --automizer "$ult" --strata "$strata" \
  --py-analyze "$py/.lake/build/bin/pyAnalyzeLaurel" --py-dialect "$py/Python/strata-python/dialects/Python.dialect.st.ion" \
  --python "$python" --regdir "$regdir" --work "$work" \
  --empty "python:$here/frontends/empty/empty.py" --empty "laurel:$here/frontends/empty/empty.lr.st" "$@"
