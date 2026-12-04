import std/[syncio, pecan]

type Instr = object
  op: string
  args: seq[int]

proc toJson(i: Instr): string =
  "{\"op\": " & toJson(i.op) & ", \"args\": " & toJson(i.args) & "}"

let mul = parser(Instr):
  match "mul("
  let a = take integer
  match ","
  let b = take integer
  match ")"
  Instr(op: "mul", args: @[a, b])
let doIt = "do()" $ Instr(op: "do", args: @[])
let dont = "don't()" $ Instr(op: "dont", args: @[])

echo show(arrayOf(find(mul | doIt | dont)), "?mul(3,4)don't()mul(2,9]do()mul(10,10)!")
