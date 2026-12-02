import std/[tables, algorithm, syncio]
let c = toCountTable("abracadabra")
var top: seq[tuple[key: char, val: int]] = @[]
for k, n in c: top.add (k, n)
top.sort(proc (a, b: tuple[key: char, val: int]): int = cmp(b.val, a.val))
for e in top: echo e.key, " ", e.val
echo "c is still a table: c['r'] = ", c['r']
