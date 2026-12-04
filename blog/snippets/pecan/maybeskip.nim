import std/[syncio, pecan]

echo show(maybe(integer), "x")
echo show(maybe("-") + numerals, "-12")
echo show(maybe("-") + numerals, "12")
echo show(skip(integer), "12")
echo show(numerals + skip(",") + numerals, "1,000")
