import std/[syncio, pecan]

echo show("[" *> integer, "[1,2]")
echo show(integer <* ",", "1,2")
echo show("[" *> arraySep(integer, ",") <* "]", "[1,2,3]")
