import std/[syncio, pecan]

type Sum = object
  left, right: int
  op: string

proc toJson(x: Sum): string =
  "{\"left\": " & toJson(x.left) & ", \"op\": " & toJson(x.op) & ", \"right\": " & toJson(x.right) & "}"

let sum = parser(Sum):
  let l = take integer
  match ws
  let o = take token
  match ws
  let r = take integer
  Sum(left: l, op: o, right: r)

echo show(sum, "12 + 99")
echo show(sum, "12 +")
