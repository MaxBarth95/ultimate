#!/bin/bash
# cvl2cfg.sh <contract.sol[:Name]> <rules.spec> <outdir> [certoraRun options...]
# cvl2cfg.sh <file.conf> <outdir>
# cvl2cfg.sh <file.conf> --output <file.cfg.json>      all rules in one file, for Ultimate, which calls this itself
#
# Compiles a Solidity contract and its CVL spec with the local fork of Certora Prover and writes one <rule>.cfg.json per
# rule (and per method of a parametric rule or an invariant) to <outdir>, which must not exist yet or be empty.
# A rule with `satisfy` has one file per satisfy, <rule>-Satisfy_..., and one for its asserts, <rule>-Assertions.
# Ultimate reads these files. Two kinds of files check a rule, and "incorrect" is the good answer to them:
#   <rule>-rule_not_vacuous.cfg.json                      the end of the rule can be reached
#   <rule>-invariant_not_trivial_postcondition.cfg.json   the invariant does not hold already without being assumed first
#
# From a .conf, the options that say what to check are used. Unchecked assumptions (optimistic_...) are not made: beyond the
# limit, Ultimate answers "unknown" and says why. Options for solvers and the cloud are ignored, all others are refused.
# Exit code 1: contract, spec or .conf are wrong. 4: something is not supported. 2: anything else, such as a missing tool.
#
# Files imported by the contract must be in directories below that of the contract.
# <outdir>/settings.json has the versions and options that the verdicts depend on, <outdir>/certora has all of Certora.
# If something in a rule is not supported, the other rules are still written, the exit code is 4, and settings.json names the
# rule and the reason under "refused". With --output, nothing is written then. Runs without network access, unless CVL_NETWORK=1.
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
# CVL_LOOPS     by default (1), loops of the contract stay loops, so that a proof holds for any number of iterations. Loops
#               that may call other contracts stay, too, unless the spec has summaries of external calls. Loops with delegatecall,
#               `new` or a call with abi.encode, those that summaries of the spec may be about, and those with hooks that use
#               requireInvariant, calls or sums are unrolled up to loop_iter iterations; run.log says which and why.
#               If a rule fails because of a variable in a loop, export it with 0. If 0, all loops are unrolled, as Certora does.
#               With CVL_REACHABLE, the default is 0.
# CVL_SOLVE     if 1, Certora solves the rules itself and nothing is exported; the verdicts are in <outdir>/certora
set -euo pipefail
die() { echo "cvl2cfg: $*" >&2; exit 2; }
conf= merged=
if [[ ${1:-} == *.conf ]]; then
	conf=$1
	[ -f "$conf" ] || die "no file $conf"
	if [ $# = 3 ] && [ "$2" = --output ]; then
		merged=$(realpath -m "$3"); tmp=$(mktemp -d "${TMPDIR:-/tmp}/cvl2cfg.XXXXXX"); trap 'rm -rf "$tmp"' EXIT; export CVL_TEMPORARY=1
		set -- "$conf" "$tmp/out"
	fi
	[ $# = 2 ] || die "usage: cvl2cfg.sh <file.conf> <outdir>, or cvl2cfg.sh <file.conf> --output <file.cfg.json>"
	set -- "" "" "$2"
fi
[ $# -ge 3 ] || die "usage: cvl2cfg.sh <contract.sol[:Name]> <rules.spec> <outdir> [certoraRun options...]"
here=$(cd "$(dirname "$(realpath "$0")")" && pwd)
sol=${1%%:*}; name=${1#"$sol"}; name=${name#:}; spec=$2; out=$3; shift 3
fork=$(realpath "${CERTORA_FORK:-$here/../../certora-prover-cfg-smt}")
if [ -z "$conf" ]; then
	solc=$(command -v "${SOLC:-solc}") || die "no Solidity compiler, set SOLC"
	[ -f "$sol" ] || die "no file $sol"
	[ -f "$spec" ] || die "no file $spec"
fi
[ -f "$fork/target/installed/certoraRun.py" ] || die "no built Certora Prover in $fork, set CERTORA_FORK"
[ -z "$(ls -A "$out" 2>/dev/null)" ] || die "$out is not empty"
for a in "$@"; do case $a in *optimistic_loop*) die "--optimistic_loop makes proofs unsound";; esac; done
if [ -z "$conf$name" ]; then
	names=$(grep -oE '^\s*contract\s+\w+' "$sol" | awk '{print $2}')
	[ "$(wc -w <<< "$names")" = 1 ] || die "give the contract as $sol:<Name>, one of:" $names
	name=$names
fi
mkdir -p "$out/certora"; out=$(realpath "$out")
if [ -n "$conf" ]; then
	info=$("$fork/.venv/bin/python" -I "$here/cvl2cfg-conf.py" "$conf" "$out/certora") || exit
	{ read -r name; read -r solc; } <<< "$info"
else
	cp "$sol" "$spec" "$out/certora/"
	(cd "$(dirname "$sol")" && find . -mindepth 2 -name '*.sol' -exec cp --parents -t "$out/certora" {} +)
fi
export CERTORA="$fork/target/installed"
[ -z "${JAVA_HOME:-}" ] || PATH="$JAVA_HOME/bin:$PATH"
# certora-tools is last, so that a real tac_optimizer is preferred
export PATH="$fork/.venv/bin:$CERTORA:$PATH:$here/certora-tools"

cmd=("$fork/.venv/bin/python" "$CERTORA/certoraRun.py" "$(basename "$sol"):$name" --verify "$name:$(basename "$spec")" --solc "$solc"
	"$@")
[ -z "$conf" ] || cmd=("$fork/.venv/bin/python" "$CERTORA/certoraRun.py" run.conf)
args=
[ "${CVL_REENTRANCY:-0}" != 1 ] || args+=' -havocAllByDefault true -havocUnresolvedCalleeBalance true'
case ${CVL_REACHABLE:-} in
	"") ;;
	*[!0-9]*|0) die "CVL_REACHABLE must be a number greater than 0";;
	*) args+=" -cfgSmtReachable $CVL_REACHABLE";;
esac
if [ -z "${CVL_LOOPS:-}" ]; then
	if [ -n "${CVL_REACHABLE:-}" ]; then CVL_LOOPS=0; else CVL_LOOPS=1; fi
fi
export CVL_LOOPS # for settings.json
case $CVL_LOOPS in
	0) ;;
	1) [ -z "${CVL_REACHABLE:-}" ] || die "CVL_LOOPS=1 and CVL_REACHABLE cannot be combined"
	   [ "${CVL_SOLVE:-0}" = 1 ] || args+=' -cfgSmtLoops true';;
	*) die "CVL_LOOPS must be 0 or 1";;
esac
[ "${CVL_SOLVE:-0}" = 1 ] || args+=' -dumpPostDSARulesMatching .* -dumpCfgSmt true'
[ -z "$args" ] || cmd+=(--prover_args "${args# }")
# If this script is killed, as Ultimate does at its timeout, Certora must end too.
watch='caller=$1 tmp=$2; shift 2
(while kill -0 "$caller" 2>/dev/null; do sleep 1; done; [ -z "$tmp" ] || rm -rf "$tmp"; kill -9 0) >/dev/null 2>&1 & w=$!
rc=0; "$@" || rc=$?; kill "$w"; exit "$rc"'
run=(timeout "${CVL_TIMEOUT:-300}" bash -c "$watch" watch $$ "${tmp:-}")
if [ "${CVL_NETWORK:-0}" != 1 ]; then
	run=(systemd-run --user --wait --pipe -q -p RestrictAddressFamilies=AF_UNIX -p "WorkingDirectory=$out/certora"
		-E "CERTORA=$CERTORA" -E "PATH=$PATH" "${run[@]}")
fi
rc=0; (cd "$out/certora" && "${run[@]}" "${cmd[@]}") > "$out/certora/run.log" 2>&1 || rc=$?
[ "${CVL_SOLVE:-0}" != 1 ] || exit $rc
"$fork/.venv/bin/python" -I "$here/cvl2cfg-collect.py" "$out" "$rc" "$name" "$fork" "$solc" "$@"
[ -z "$merged" ] || "$fork/.venv/bin/python" -I "$here/cvl2cfg-merge.py" "$out" "$merged"
