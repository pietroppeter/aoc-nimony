import std/[syncio, pecan]

type Packet = object
  isInt: bool
  value: int
  items: seq[Packet]

proc toJson(p: Packet): string =
  if p.isInt: toJson(p.value) else: toJson(p.items)

proc num(v: int): Packet = Packet(isInt: true, value: v, items: @[])
proc list(xs: seq[Packet]): Packet = Packet(isInt: false, value: 0, items: xs)

type Pair = object
  left, right: Packet

proc toJson(p: Pair): string =
  "{\"left\": " & toJson(p.left) & ", \"right\": " & toJson(p.right) & "}"

proc packet(): Parser[Packet] =
  let item = integer.map(num) | lazy(packet)
  ("[" *> maybeArraySep(item, ",") <* "]").map(list)

let pair = parser(Pair):
  let l = take packet()
  match nl
  let r = take packet()
  Pair(left: l, right: r)

echo show(arraySep(pair, nl + nl), "[3,1,4,1,5]\n[]\n\n[[9],[2,6,5]]\n[[3],5]")
