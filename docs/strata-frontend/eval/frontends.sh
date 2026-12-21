#!/bin/bash
# Other languages through Strata into Ultimate (docs/strata-frontend/python.md, other-languages.md): Python via
# Strata-Python, Laurel via Strata-CLI, Solidity via Strata-Solidity and Java via jverify, each to Strata Core, then
# strataToBoogie + Automizer. See frontends.py for the stages.
#
# Usage: frontends.sh <strataToBoogie> <UAutomizer-linux dir> <Strata-CLI strata> <Strata-Python dir> <venv python>
#                     <work dir> [frontends.py options, e.g. --list programs.txt or --program python:x.py]
#   <Strata-Python dir> is a built Strata-Python checkout (lake build pyAnalyzeLaurel); <venv python> a Python with
#   its strata and strata_python packages installed (and amazon.ion, which they pull in).
# Optional, for Solidity and Java programs:
#   STRATA_SOLIDITY=<built Strata-Solidity checkout>  (.lake/build/bin/strataSolidity; solc must be on PATH)
#   JVERIFY=<jverify checkout> with ./gradlew :verifier:installDist and Strata/StrataCLI built,
#   JVERIFY_JAVA=<JDK 25 home> to run it, JVERIFY_CLASSPATH=<test compile classpath of jverify's :examples> for its
#   examples (jqwik, Jackson; Gradle prints it with sourceSets.test.compileClasspath.asPath).
# The empty programs in frontends/empty give each front end's prelude for the pruning experiment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 6 ] || { sed -n '2,16p' "$0"; exit 2; }
exporter=$(realpath "$1"); ult=$(realpath "$2"); strata=$(realpath "$3"); py=$(realpath "$4"); python=$5; work=$6
shift 6
regdir=$(realpath "$here/../../../trunk/examples/programs/regression/strata")
export PATH="$ult:$(dirname "$exporter"):$PATH"
extra=()
if [ -n "${STRATA_SOLIDITY:-}" ]; then
  extra+=(--solidity "$(realpath "$STRATA_SOLIDITY")/.lake/build/bin/strataSolidity"
          --empty "solidity:$here/frontends/empty/empty.sol")
fi
if [ -n "${JVERIFY:-}" ]; then
  j=$(realpath "$JVERIFY")
  extra+=(--jverify "$j/verifier/build/install/verifier/bin/verifier" --jverify-strata "$j/Strata"
          --jverify-java "${JVERIFY_JAVA:?set JVERIFY_JAVA to a JDK 25}" --empty "java:$here/frontends/empty/Empty.java"
          --jverify-classpath "${JVERIFY_CLASSPATH:-}")
fi
exec python3 -I "$here/frontends.py" --exporter "$exporter" --automizer "$ult" --strata "$strata" \
  --py-analyze "$py/.lake/build/bin/pyAnalyzeLaurel" --py-dialect "$py/Python/strata-python/dialects/Python.dialect.st.ion" \
  --python "$python" --regdir "$regdir" --work "$work" \
  --empty "python:$here/frontends/empty/empty.py" --empty "laurel:$here/frontends/empty/empty.lr.st" "${extra[@]}" "$@"
