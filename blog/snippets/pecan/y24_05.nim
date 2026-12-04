import std/[syncio, pecan]

type Manual = object
  rules: seq[tuple[a: int, b: int]]
  updates: seq[seq[int]]

proc toJson(m: Manual): string =
  "{\"rules\": " & toJson(m.rules) & ", \"updates\": " & toJson(m.updates) & "}"

let rule = tuple2Sep(integer, "|", integer)
let update = arraySep(integer, ",")
let manual = parser(Manual):
  let rs = take arraySep(rule, nl)
  match nl + nl
  let us = take arraySep(update, nl)
  Manual(rules: rs, updates: us)

echo show(input(manual), "11|22\n22|33\n11|33\n\n11,22,33\n33,11\n")
