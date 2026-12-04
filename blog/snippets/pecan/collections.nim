import std/[syncio, pecan]

echo show(arrayOf(digit), "12345")
echo show(arraySep(integer, ","), "1,2,3,4")
echo show(objectSep(alphas, "=", integer, ";"), "foo=33;bar=1")
