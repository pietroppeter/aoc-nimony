import std/[syncio, pecan]

let pair = tuple2Sep(integer, "   ", integer)
echo show(arraySep(pair, nl), "12   40\n7   31\n25   9")
