import std/[syncio, pecan]

type Robot = object
  pos, vel: tuple[a: int, b: int]

let xy = tuple2Sep(integer, ",", integer)
let robot = parser(Robot):
  let p = take("p=" *> xy)
  match " "
  let v = take("v=" *> xy)
  Robot(pos: p, vel: v)

echo show(arraySep(robot, nl), "p=0,4 v=3,-3\np=6,3 v=-1,-3\np=10,3 v=-1,2")
