import std/[syncio, pecan]

let even = integer.check(proc (x: int): bool {.closure.} = x mod 2 == 0, "an even number")
echo show(even, "12")
echo show(even, "13")
