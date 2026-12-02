import std/[tables, syncio]
var c = toCountTable("abracadabra")
c.inc('z', 3)
echo $c
echo c['a'], " ", c['q'], " ", c.len
let (k, n) = c.largest
echo "largest: ", k, " ", n
