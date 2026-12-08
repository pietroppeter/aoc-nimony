## Advent of Code helpers for the Nimony AoC phone app.
##
## The app puts the puzzle input (or the example, when you run "Test")
## at `input.txt` next to your program. On this target `int` is 32 bits:
## use `int64` (the `ints64` helpers below) when answers get big.

import std/[syncio, strutils, parseutils]

proc input*(): string {.raises.} =
  ## The whole input file, without the trailing newline.
  result = readFile("input.txt")
  while result.len > 0 and result[result.len - 1] in {'\n', '\r'}:
    result.setLen result.len - 1

proc lines*(): seq[string] {.raises.} =
  ## The input split into lines.
  result = input().splitLines

proc blocks*(): seq[string] {.raises.} =
  ## The input split on blank lines (paragraphs).
  result = input().replace("\r\n", "\n").split("\n\n")

proc grid*(): seq[string] {.raises.} =
  ## The input as a grid of rows: `g[y][x]`.
  result = lines()

proc isTest*(): bool =
  ## True when the program runs on an example (the Test button), false on your
  ## puzzle input (the Input button): for code that must differ, such as a
  ## puzzle whose example uses other constants than the real input.
  ## The app writes the button as `mode.txt` next to `input.txt`.
  try:
    result = readFile("mode.txt") != "input"
  except:
    # no mode.txt (an older page): the example is whatever is not puzzle.txt
    try:
      result = readFile("input.txt") != readFile("puzzle.txt")
    except:
      result = true

proc ints64*(s: string): seq[int64] =
  ## Every integer in `s`, with its sign: "a=-3, b=12" gives @[-3, 12].
  result = @[]
  var i = 0
  while i < s.len:
    if s[i] in {'0'..'9'} or (s[i] == '-' and i + 1 < s.len and s[i + 1] in {'0'..'9'}):
      var v: BiggestInt = 0
      let n = parseBiggestInt(s.toOpenArray(i, s.len - 1), v)
      if n > 0:
        result.add int64(v)
        i += n
      else:
        inc i
    else:
      inc i

proc ints*(s: string): seq[int] =
  ## Every integer in `s` as `int` (32 bits here: see `ints64`).
  result = @[]
  for x in ints64(s): result.add int(x)

proc answer*(part: int; value: int64) =
  ## Prints `Part 1: 42`; the app checks it against your expected answer.
  echo "Part ", part, ": ", value

proc answer*(part: int; value: string) =
  echo "Part ", part, ": ", value

proc run*(solve: proc () {.raises, nimcall.}) =
  ## Runs `solve` and reports an error (a bad index, a failed `parseInt`, …)
  ## instead of stopping with no output.
  try:
    solve()
  except ErrorCode as e:
    echo "Error: ", e
