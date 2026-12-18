#!/bin/bash
# Golden tests of the Strata Core to Boogie exporter.
#
# Usage: tests/run_tests.sh <strataToBoogie binary> [--update]
#
# For every tests/<name>.core.st the exporter is run, and its exit code and
# stdout (the JSON diagnostics) are compared with tests/expected/<name>.out.
# When the exit code is 0, the written .bpl and .bpl.map.json are compared with
# tests/expected/<name>.bpl and tests/expected/<name>.bpl.map.json.
# With --update the expected files are rewritten instead.
# Exits non-zero if any test differs.
set -u
if [ $# -lt 1 ]; then echo "usage: $0 <strataToBoogie binary> [--update]" >&2; exit 2; fi
BIN=$(realpath "$1")
UPDATE=${2:-}
HERE=$(cd "$(dirname "$0")" && pwd)
EXP="$HERE/expected"
OUT=$(mktemp -d)
trap 'rm -rf "$OUT"' EXIT
mkdir -p "$EXP"
fail=0
cd "$HERE" || exit 2
for src in *.core.st; do
  name=$(basename "$src" .core.st)
  "$BIN" "$src" "$OUT/$name.bpl" > "$OUT/$name.stdout"
  rc=$?
  { echo "exit: $rc"; cat "$OUT/$name.stdout"; } > "$OUT/$name.out"
  files=("$name.out")
  [ $rc -eq 0 ] && files+=("$name.bpl" "$name.bpl.map.json")
  if [ "$UPDATE" = "--update" ]; then
    rm -f "$EXP/$name.out" "$EXP/$name.bpl" "$EXP/$name.bpl.map.json"
    for f in "${files[@]}"; do cp "$OUT/$f" "$EXP/$f"; done
    echo "updated $name (exit $rc)"
    continue
  fi
  ok=1
  for f in "${files[@]}"; do
    if ! diff -u "$EXP/$f" "$OUT/$f"; then ok=0; fi
  done
  # A test that used to produce Boogie must still do so, and vice versa.
  if [ $rc -ne 0 ] && [ -e "$EXP/$name.bpl" ]; then
    echo "$name: expected Boogie output, got exit $rc"; ok=0
  fi
  if [ $ok -eq 1 ]; then echo "PASS $name (exit $rc)"; else echo "FAIL $name"; fail=1; fi
done
exit $fail
