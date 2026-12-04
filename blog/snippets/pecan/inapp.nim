import std/[syncio, pecan]

import std/aoc

# In the app: input() is your puzzle input (or the example, with Test).
let report = arraySep(integer, " ")
let reports = arraySep(report, nl)

proc solve() {.raises.} =
  let rs = parse(input(reports), input())
  var safe = 0
  for r in rs:
    var up = true
    var down = true
    for i in 1 ..< r.len:
      let d = r[i] - r[i - 1]
      if d < 1 or d > 3: up = false
      if d > -1 or d < -3: down = false
    if up or down: inc safe
  answer 1, safe

run solve
