import std/[syncio, strutils, sequtils, tables, aoc]
proc solve(s:string):(int64,int64)=
  var a,b:seq[int]
  for line in s.strip.splitLines:
    let p=line.splitWhitespace
    a.add parseInt(p[0]); b.add parseInt(p[1])
  var counts=initCountTable[int]()
  for x in b: counts.inc x
  for x in a: result[1]+=int64(x)*int64(counts[x])
run solve
