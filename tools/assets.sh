#!/bin/sh
# assets.sh: precompile the std for wasm32 and pack it (app/assets/{src,cache}.pack.gz, stdindex.json).
# Needs the patched nimony at $NIMONY; std/aoc.nim and std/pecan.nim are copied to $NIMONY/lib/std/.
# The tool wasm files come from wb.sh (app/assets/<tool>.wasm.gz).
set -e
NIMONY=/nimony  # the packs store absolute paths and the worker expects /nimony
T=$(cd $(dirname $0) && pwd); A=$T/../app/assets
export XDG_CACHE_HOME=${XDG_CACHE_HOME:-/sc}
for m in aoc pecan; do cp $T/../std/$m.nim $NIMONY/lib/std/$m.nim; done
P=$(mktemp -d); cp $T/prelude.nim $P/ && (cd $P && $NIMONY/bin/nimony w --out:prelude.wasm prelude.nim)
# the stdcache dir and its w-xxx subdir are hashed: update STD, xdir and optionkey in app/worker.js if they change
S=$(dirname $(ls -td $XDG_CACHE_HOME/nimony/stdlib/*/bin/*/w-* | head -1)); echo "stdcache: $S"
grep -o 'optionkey\\3A[0-9A-F]*' $P/nimcache/*.build.nif | head -1
mkdir -p $A; cd $A
X=$(mktemp -d); for t in pack stdindex; do (cd $X && $NIMONY/bin/nimony c --out:$X/$t $T/$t.nim >/dev/null); done
$X/pack src.pack.gz $(find $NIMONY/lib -name "*.nim" | sort) $NIMONY/doc/language.md $NIMONY/doc/stdlib.md $NIMONY/doc/differences.md $NIMONY/doc/porting.md
$X/pack cache.pack.gz $(ls $S/*.s.nif $S/*.s.idx.nif $S/*.s.deps.nif $S/w-*/*.x.nif)
$X/stdindex $S stdindex.json $P/nimcache
