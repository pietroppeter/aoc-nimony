import std/[tables, strutils]
template probe(label: string; body: untyped) =
  try: echo label, ": ", body
  except AssertionDefect as e: echo label, ": AssertionDefect, ", e.msg.split("` ")[^1]
let fresh = toCountTable("abracadabra")
var c = fresh
c.sort()
probe "c['a']": c['a']
probe "'a' in c": 'a' in c
probe "getOrDefault('a')": c.getOrDefault('a')
probe "c == fresh": c == fresh
probe "fresh == c": fresh == c
var n = 0
probe "pop('a')": c.pop('a', n)
