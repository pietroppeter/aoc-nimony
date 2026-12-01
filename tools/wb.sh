#!/bin/sh
# wb.sh TOOL: compile one of Nimony's tools (nifler2 nimsem shoggoth jorogumo) to wasm with Nimony,
# pretending to be raw-syscall Linux, then relink with jorogumo --host-imports (syscalls become env imports).
# NIMONY = patched nimony checkout (patches/nimony.diff), with ../nativenif patched (patches/nativenif.diff).
n=$1; NIMONY=${NIMONY:-$HOME/nimony}; W=${WBUILD:-$(pwd)/wbuild}; mkdir -p $W
cd $NIMONY
case $n in nimsem) s=src/nimony/nimsem.nim;; shoggoth) s=src/lengc/shoggoth/shoggoth.nim;; nifler2) s=src/nifler2/nifler2.nim;; jorogumo) s=../nativenif/src/jorogumo/jorogumo.nim;; esac
# no -d:release: release builds get argv 3 bytes short on wasm (see the About page)
bin/nimony w --silentMake -d:linux -d:posix -d:nimNoLibc --nimcache:$W/nc-$n --out:$W/$n.wasm $s > $W/$n.log 2>&1
echo "== $n rc=$?"; grep Error $W/$n.log | sort | uniq -c | sort -rn | head -12
# relink with host imports: same inputs as the build plan's jorogumo step, in order
b=$(ls $W/nc-$n/w/*.final.build.nif)
ins=$(python3 -c "
import re,sys
s=open('$b').read(); i=s.index('(do jorogumo'); j=s.index('(output',i)
print(' '.join(re.findall(r'\(input \"([^\"]+)\"\)', s[i:j])))")
bin/jorogumo w --plat:standalone --plat:wasm32 --host-imports $JFLAGS -o:$W/$n.wasm $ins && gzip -9kf $W/$n.wasm && ls -la $W/$n.wasm*
