# expect: compile error
import std/[tables, syncio]
let c = toCountTable("abracadabra")
var e: CountEntry[char] = c.largest
echo e.key
