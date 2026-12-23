#!/bin/bash
# run_mcu1.sh <old|new> <test class>: one test class with a 600 s limit, result in mcu1_<old|new>/<class>.log
J=/home/max/.claude/jobs/94217fac/tmp; S=/home/max/Documents/GIT/ultimate-fork/ultimate-strata-strings/trunk/source
CP=$(cat $J/cp_utils.txt)
if [ "$1" = old ]; then CP=$(echo "$CP" | sed "s|$S/Library-SMTLIB/target/classes:||; s|$S/Library-SmtLibUtils/target/classes|$(ls $J/base/plugins/de.uni_freiburg.informatik.ultimate.lib.smtlibutils_*.jar):$(ls $J/base/plugins/de.uni_freiburg.informatik.ultimate.lib.smtlib_*.jar)|; s|$S/SMTSolverBridge/target/classes|$(ls $J/base/plugins/de.uni_freiburg.informatik.ultimate.smtsolver.external_*.jar)|"); fi
d=$J/mcu1_$1; mkdir -p $d/wd_$2; cd $d/wd_$2
PATH=$J/base:$PATH timeout 600 java -ea -Xss16m -Xmx3G -cp $J/t5:$CP org.junit.runner.JUnitCore $2 > $d/$2.log 2>&1
echo "exit $?" >> $d/$2.log
cd $d && rm -rf wd_$2
