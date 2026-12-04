import std/[syncio, pecan]

let counted = (integer <* ":").andThen(proc (n: int): Parser[seq[string]] {.closure.} =
  tupleOf(alpha, "", n))
echo show(counted, "3:abcde")
echo show(counted, "6:abcde")
