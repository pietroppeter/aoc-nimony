import std/[tables, syncio]
let c = toCountTable("abracadabra")
let e: tuple[key: char, val: int] = c.largest
echo e.key, " ", e.val
