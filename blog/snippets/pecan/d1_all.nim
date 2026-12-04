import std/[syncio, pecan]

const elves = "3120\n4410\n2280\n\n6100\n\n1950\n2760\n\n5030\n3080\n1400\n\n9900"
echo show(arraySep(arraySep(integer, nl), nls), elves)
