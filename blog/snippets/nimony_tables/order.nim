import std/[tables, syncio]
var t = initTable[string, int]()
for w in ["one", "two", "three", "four", "five", "six"]:
  t[w] = w.len
for k, v in t: echo k, " ", v
