import std/[syncio, pecan]

type Tree = object
  leaf: bool
  value: int
  kids: seq[Tree]

proc toJson(t: Tree): string =
  if t.leaf: toJson(t.value) else: toJson(t.kids)

proc intOrTuple(): Parser[Tree] =
  let leaf = integer.map(proc (v: int): Tree {.closure.} =
    Tree(leaf: true, value: v, kids: @[]))
  let pair = "{" *> tuple2Sep(lazy(intOrTuple), ";", lazy(intOrTuple)) <* "}"
  leaf | pair.map(proc (p: tuple[a: Tree, b: Tree]): Tree {.closure.} =
    Tree(leaf: false, value: 0, kids: @[p.a, p.b]))

echo show(intOrTuple(), "{{1;{5;7}};{12;3}}")
