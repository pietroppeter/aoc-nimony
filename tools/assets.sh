#!/bin/sh
# assets.sh: precompile the std for wasm32 and pack it (app/assets/{src,cache}.pack.gz, stdindex.json).
# Needs the patched nimony at $NIMONY with std/aoc.nim copied to $NIMONY/lib/std/aoc.nim.
# The tool wasm files come from wb.sh (app/assets/<tool>.wasm.gz).
set -e
NIMONY=/nimony;  # the packs store absolute paths and the worker expects /nimony
 T=$(cd $(dirname $0) && pwd); A=$T/../app/assets
export XDG_CACHE_HOME=${XDG_CACHE_HOME:-/sc}
cp $T/../std/aoc.nim $NIMONY/lib/std/aoc.nim
P=$(mktemp -d); cp $T/prelude.nim $P/ && (cd $P && $NIMONY/bin/nimony w --out:prelude.wasm prelude.nim)
# the stdcache dir and its w-xxx subdir are hashed: update STD, xdir and optionkey in app/worker.js if they change
S=$(ls -d $XDG_CACHE_HOME/nimony/stdlib/*/bin/* | head -1); echo "stdcache: $S"
grep -o 'optionkey\\3A[0-9A-F]*' $P/nimcache/*.build.nif | head -1
mkdir -p $A; cd $A
python3 $T/pack.py src.pack.gz $(find $NIMONY/lib -name "*.nim" | sort) $NIMONY/doc/language.md $NIMONY/doc/stdlib.md $NIMONY/doc/differences.md $NIMONY/doc/porting.md
python3 $T/pack.py cache.pack.gz $(ls $S/*.s.nif $S/*.s.idx.nif $S/*.s.deps.nif $S/w-*/*.x.nif)
python3 $T/stdindex.py $S stdindex.json $P/nimcache
