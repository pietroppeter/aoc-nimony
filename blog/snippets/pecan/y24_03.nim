import std/[syncio, pecan]

let op = "mul(" *> tuple2Sep(integer, ",", integer) <* ")"
echo show(arrayOf(find(op)), "?mul(3,4)where(mul(2,9]mul(10,10)!")
