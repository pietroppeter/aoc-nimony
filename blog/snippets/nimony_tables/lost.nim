import std/[tables, syncio]
for s in ["abracadabra", "mississippi", "hello world", "advent of code", "nimony"]:
  var c = toCountTable(s)
  let fresh = c
  c.sort()
  var lost = ""
  for k, v in fresh:
    if c.getOrDefault(k) != v: lost.add k
  echo s, ": lost ", lost.len, "/", fresh.len, " [", lost, "]"
