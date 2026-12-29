#!/bin/bash
# cert.sh <srcdir> <outdir> <prover args...>: local Certora run without internet sockets
src=$1; out=$2; shift 2; mkdir -p $out; cp $src/* $out/; cd $out
sol=$(ls *.sol)
systemd-run --user --wait --pipe -q -p RestrictAddressFamilies=AF_UNIX -p WorkingDirectory=$out \
 -E CERTORA=/home/max/Documents/GIT/ultimate-fork/certora-prover-cfg-smt/target/installed -E PATH=/home/max/Documents/GIT/ultimate-fork/certora-prover-cfg-smt/.venv/bin:/home/max/Documents/GIT/ultimate-fork/certora-prover-cfg-smt/target/installed:/home/max/.sdkman/candidates/java/21.0.5-amzn/bin:/home/max/Documents/GIT/ultimate-fork/ultiamte-CVL/releaseScripts/default/UAutomizer-linux:/usr/bin:/bin \
 timeout 100 /home/max/Documents/GIT/ultimate-fork/certora-prover-cfg-smt/.venv/bin/python /home/max/Documents/GIT/ultimate-fork/certora-prover-cfg-smt/target/installed/certoraRun.py $sol:ZeroTokenBank --verify ZeroTokenBank:rule.spec --solc /home/max/Documents/GIT/ultimate-fork/strata-study/strata-eval-2026-12/tools/solidity/solc "$@" > $out/run.log 2>&1
echo "$out exit $?"; tail -n 12 $out/run.log | cut -c1-250
