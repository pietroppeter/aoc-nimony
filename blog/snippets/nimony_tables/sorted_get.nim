import std/[tables, syncio]
var c = toCountTable("abracadabra")
c.sort()
echo c['a']
