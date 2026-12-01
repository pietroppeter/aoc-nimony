import std/[syncio, strutils, sequtils, algorithm, tables, aoc]

proc solve() {.raises.} =
  var a, b: seq[int] = @[]
  for line in lines():
    let v = ints(line)
    a.add v[0]
    b.add v[1]
  a.sort()
  b.sort()
  var p1 = 0'i64
  for i in 0 ..< a.len: p1 += int64(abs(a[i] - b[i]))
  answer 1, p1
  var counts = initCountTable[int]()
  for x in b: counts.inc x
  var p2 = 0'i64
  for x in a: p2 += int64(x) * int64(counts[x])
  answer 2, p2

run solve
