import std/[tables, syncio]
let fresh = toCountTable("abracadabra")
var c = fresh
c.sort()
for k, n in c: echo k, " ", n
echo "getOrDefault('a') = ", c.getOrDefault('a')
echo "smallest: ", c.smallest.key, ", largest: ", c.largest.key
echo "c == fresh: ", c == fresh
echo "fresh == c: ", fresh == c
