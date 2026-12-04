import std/[syncio, pecan]

type Equation = object
  test: int64
  numbers: seq[int]

proc toJson(e: Equation): string =
  "{\"test\": " & toJson(e.test) & ", \"numbers\": " & toJson(e.numbers) & "}"

let equation = parser(Equation):
  let t = take integer64
  match ": "
  let ns = take arraySep(integer, " ")
  Equation(test: t, numbers: ns)

echo show(arraySep(equation, nl), "3267: 81 40 27\n21037: 9 7 18 13\n7290000000: 6 8 6 15")
