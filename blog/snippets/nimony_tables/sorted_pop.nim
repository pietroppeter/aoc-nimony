import std/[tables, syncio]
var c = toCountTable("abracadabra")
c.sort()
var n = 0
echo "pop('a'): ", c.pop('a', n), " ", n
