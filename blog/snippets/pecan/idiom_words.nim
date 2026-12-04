import std/[syncio, pecan]

# Words instead of operators: each is one line over pecan.
proc after[T](p: Parser[T]; prefix: string): Parser[T] {.untyped.} = prefix *> p
proc pairOf[A, B](a: Parser[A]; sep: string; b: Parser[B]): Parser[tuple[a: A, b: B]] {.untyped.} = tuple2Sep(a, sep, b)
proc sepBy[T](p: Parser[T]; sep: Parser[string]): Parser[seq[T]] {.untyped.} = arraySep(p, sep)
proc into[A, B](p: Parser[A]; f: proc (a: A): B {.closure.}): Parser[B] {.untyped.} = p.map(f)

type
  Vec = object
    x, y: int
  Robot = object
    pos, vel: Vec

proc vec(t: tuple[a: int, b: int]): Vec = Vec(x: t.a, y: t.b)
proc robot(t: tuple[a: Vec, b: Vec]): Robot = Robot(pos: t.a, vel: t.b)

let xy = pairOf(integer, ",", integer).into(vec)
let robots = pairOf(xy.after("p="), " ", xy.after("v=")).into(robot).sepBy(nl)

echo show(robots, "p=0,4 v=3,-3\np=6,3 v=-1,-3\np=10,3 v=-1,2")
