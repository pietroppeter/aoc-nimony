import std/[syncio, pecan]

type
  Vec = object
    x, y: int
  Machine = object
    buttA, buttB, prize: Vec

proc toJson(v: Vec): string = "{\"x\": " & toJson(v.x) & ", \"y\": " & toJson(v.y) & "}"
proc toJson(m: Machine): string =
  "{\"buttA\": " & toJson(m.buttA) & ", \"buttB\": " & toJson(m.buttB) & ", \"prize\": " & toJson(m.prize) & "}"

let button = parser(Vec):
  match ": X+"
  let dx = take integer
  match ", Y+"
  let dy = take integer
  Vec(x: dx, y: dy)

let prize = parser(Vec):
  match "Prize: X="
  let x = take integer
  match ", Y="
  let y = take integer
  Vec(x: x, y: y)

let machine = parser(Machine):
  let a = take("Button A" *> button)
  match nl
  let b = take("Button B" *> button)
  match nl
  let p = take prize
  Machine(buttA: a, buttB: b, prize: p)

echo show(arraySep(machine, nl + nl), "Button A: X+17, Y+84\nButton B: X+50, Y+12\nPrize: X=3400, Y=6600\n\nButton A: X+31, Y+62\nButton B: X+70, Y+25\nPrize: X=10011, Y=4750")
