import std/[syncio, strutils, pecan]

type
  Vec = object
    x, y: int
  Robot = object
    pos, vel: Vec

# Step by step on a Scan, like std/parseutils: each call reads and says if it worked.
proc readVec(s: var Scan; v: var Vec): bool =
  s.get(integer, v.x) and s.lit(",") and s.get(integer, v.y)

var robots: seq[Robot] = @[]
for line in splitLines("p=0,4 v=3,-3\np=6,3 v=-1,-3\np=10,3 v=-1,2"):
  var s = initScan(line)
  var r = default(Robot)
  if s.lit("p=") and s.readVec(r.pos) and s.lit(" v=") and s.readVec(r.vel) and s.atEnd:
    robots.add r
  else:
    echo "line ", robots.len + 1, ": ", errorMessage(s)
echo toJson(robots)
