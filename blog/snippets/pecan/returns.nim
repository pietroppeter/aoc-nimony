import std/[syncio, pecan]

echo show("yes" $ true, "yes")
echo show(("a" | "b") $ 7, "b")
echo show(integer $ "a number", "42")
