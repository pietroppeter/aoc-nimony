import std/[tables, syncio]
var c = toCountTable("abracadabra")
c.sort()
c.del('a')
echo c.len, " ", $c
