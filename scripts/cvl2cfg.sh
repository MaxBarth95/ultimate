#!/bin/bash
# cvl2cfg.sh <contract.sol[:Name]> <rules.spec> <outdir> [certoraRun options...]
#
# Compiles a Solidity contract and its CVL spec with the local fork of Certora Prover and writes one <rule>.cfg.json per
# rule (and per method of a parametric rule or an invariant) to <outdir>, which must not exist yet or be empty.
# A rule with `satisfy` has one file per satisfy, <rule>-Satisfy_..., and one for its asserts, <rule>-Assertions.
# Ultimate reads these files. Two kinds of files check a rule, and "incorrect" is the good answer to them:
#   <rule>-rule_not_vacuous.cfg.json                      the end of the rule can be reached
#   <rule>-invariant_not_trivial_postcondition.cfg.json   the invariant does not hold already without being assumed first
#
# Files imported by the contract must be in directories below that of the contract.
# <outdir>/settings.json has the versions and options that the verdicts depend on, <outdir>/certora has all of Certora.
# Fails unless Certora exported every rule. Runs without network access, unless CVL_NETWORK=1.
#
# CERTORA_FORK  the fork of Certora Prover, already built   (default: ../certora-prover-cfg-smt next to this repository)
# SOLC          the Solidity compiler                       (default: solc)
# JAVA_HOME     Java 21 or newer
# CVL_TIMEOUT   seconds for Certora                         (default: 300)
# CVL_REENTRANCY  if 1, a call to an unknown contract may also change the storage of the caller and the balance of the
#               callee, in any way. Certora's default assumes that it does not, so a proof does not cover reentrancy.
# CVL_REACHABLE  a number k: checks each invariant on the states that the contract can reach from its constructor, instead of
#               one call at a time. Rules are left out. Writes per invariant, for cvl-reach.py:
#                 <inv>-loop.cfg.json         any number of calls: "correct" is a proof, "incorrect" is a real violation
#                 <inv>-bounded.cfg.json      at most k calls: only "incorrect" says something, but it is found more often
#                 <inv>-constructor-rule_not_vacuous.cfg.json   the constructor can succeed ("incorrect" is the good answer)
# CVL_SOLVE     if 1, Certora solves the rules itself and nothing is exported; the verdicts are in <outdir>/certora
set -euo pipefail
die() { echo "cvl2cfg: $*" >&2; exit 2; }
[ $# -ge 3 ] || die "usage: cvl2cfg.sh <contract.sol[:Name]> <rules.spec> <outdir> [certoraRun options...]"
here=$(cd "$(dirname "$(realpath "$0")")" && pwd)
sol=${1%%:*}; name=${1#"$sol"}; name=${name#:}; spec=$2; out=$3; shift 3
fork=$(realpath "${CERTORA_FORK:-$here/../../certora-prover-cfg-smt}")
solc=$(command -v "${SOLC:-solc}") || die "no Solidity compiler, set SOLC"
[ -f "$sol" ] || die "no file $sol"
[ -f "$spec" ] || die "no file $spec"
[ -f "$fork/target/installed/certoraRun.py" ] || die "no built Certora Prover in $fork, set CERTORA_FORK"
[ -z "$(ls -A "$out" 2>/dev/null)" ] || die "$out is not empty"
for a in "$@"; do case $a in *optimistic_loop*) die "--optimistic_loop makes proofs unsound";; esac; done
if [ -z "$name" ]; then
	names=$(grep -oE '^\s*contract\s+\w+' "$sol" | awk '{print $2}')
	[ "$(wc -w <<< "$names")" = 1 ] || die "give the contract as $sol:<Name>, one of:" $names
	name=$names
fi
mkdir -p "$out/certora"; out=$(realpath "$out")
cp "$sol" "$spec" "$out/certora/"
(cd "$(dirname "$sol")" && find . -mindepth 2 -name '*.sol' -exec cp --parents -t "$out/certora" {} +)
export CERTORA="$fork/target/installed"
[ -z "${JAVA_HOME:-}" ] || PATH="$JAVA_HOME/bin:$PATH"
# certora-tools is last, so that a real tac_optimizer is preferred
export PATH="$fork/.venv/bin:$CERTORA:$PATH:$here/certora-tools"

cmd=("$fork/.venv/bin/python" "$CERTORA/certoraRun.py" "$(basename "$sol"):$name" --verify "$name:$(basename "$spec")" --solc "$solc"
	"$@")
args=
[ "${CVL_REENTRANCY:-0}" != 1 ] || args+=' -havocAllByDefault true -havocUnresolvedCalleeBalance true'
case ${CVL_REACHABLE:-} in
	"") ;;
	*[!0-9]*|0) die "CVL_REACHABLE must be a number greater than 0";;
	*) args+=" -cfgSmtReachable $CVL_REACHABLE";;
esac
[ "${CVL_SOLVE:-0}" = 1 ] || args+=' -dumpPostDSARulesMatching .* -dumpCfgSmt true'
[ -z "$args" ] || cmd+=(--prover_args "${args# }")
run=(timeout "${CVL_TIMEOUT:-300}")
if [ "${CVL_NETWORK:-0}" != 1 ]; then
	run=(systemd-run --user --wait --pipe -q -p RestrictAddressFamilies=AF_UNIX -p "WorkingDirectory=$out/certora"
		-E "CERTORA=$CERTORA" -E "PATH=$PATH" "${run[@]}")
fi
rc=0; (cd "$out/certora" && "${run[@]}" "${cmd[@]}") > "$out/certora/run.log" 2>&1 || rc=$?
[ "${CVL_SOLVE:-0}" != 1 ] || exit $rc
"$fork/.venv/bin/python" -I "$here/cvl2cfg-collect.py" "$out" "$rc" "$name" "$fork" "$solc" "$@"
