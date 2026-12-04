import std/[syncio, pecan]

echo show("a" + "b", "ab")
echo show(digit + digit, "12")
echo show(arrayOf(digit) + ("," *> arrayOf(digit)), "12,34")
echo show(many(digit), "1234")
echo show(maybe("x") + "y", "y")
