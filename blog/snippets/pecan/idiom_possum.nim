import std/[syncio, pecan]

type
  Vec = object
    x, y: int
  Robot = object
    pos, vel: Vec

let xy = parser(Vec):
  let x = take integer
  match ","
  let y = take integer
  Vec(x: x, y: y)
let robot = parser(Robot):
  let p = take("p=" *> xy)
  let v = take(" v=" *> xy)
  Robot(pos: p, vel: v)

echo show(arraySep(robot, nl), "p=0,4 v=3,-3\np=6,3 v=-1,-3\np=10,3 v=-1,2")
