import std/[syncio, pecan]

type Packet = object
  isInt: bool
  value: int
  items: seq[Packet]

proc toJson(p: Packet): string =
  if p.isInt: toJson(p.value) else: toJson(p.items)

proc num(v: int): Packet = Packet(isInt: true, value: v, items: @[])
proc list(xs: seq[Packet]): Packet = Packet(isInt: false, value: 0, items: xs)

proc packet(): Parser[Packet] =
  let item = integer.map(num) | lazy(packet)
  ("[" *> arraySep(item, ",") <* "]").map(list)

echo show(rows(packet(), nl, nl + nl), "[3,1,4,1,5]\n[3,1,4,2]\n\n[[9],[2,6,5]]\n[[3],5]\n\n[8]\n[[9,7,[9]]]")
echo show(rows(packet(), nl, nl + nl), "[3,1,4,1,5]\n[]\n\n[[9],[2,6,5]]\n[[3],5]")
