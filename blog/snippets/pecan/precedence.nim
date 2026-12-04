# expect: compile error
import std/[syncio, pecan]

echo show("a" | "b" $ 7, "b")
