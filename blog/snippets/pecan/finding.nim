import std/[syncio, pecan]

echo show(find(integer), "the answer is 42!")
echo show(findAll(integer), "a1b22c333")
echo show(findAll("mul(" *> tuple2Sep(integer, ",", integer) <* ")"), "xmul(2,4)%mul[3,7]!mul(5,5)+mul(32,64]")
