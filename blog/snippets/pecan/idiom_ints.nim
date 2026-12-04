import std/[syncio, strutils, aoc]

# No parser at all: std/aoc's ints() takes every integer on the line.
for line in splitLines("p=0,4 v=3,-3\np=6,3 v=-1,-3\np=10,3 v=-1,2"):
  let n = ints(line)
  echo "pos ", n[0], ",", n[1], "  vel ", n[2], ",", n[3]
