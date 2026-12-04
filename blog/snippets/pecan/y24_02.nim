import std/[syncio, pecan]

let report = arraySep(integer, " ")
echo show(arraySep(report, nl), "4 6 9 10\n20 17 15 14 9\n1 3 2 5")
