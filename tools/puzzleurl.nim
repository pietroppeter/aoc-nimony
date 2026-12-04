# puzzleurl.nim FILE [BASE]: a link that opens the app with a day's puzzle text and examples.
# FILE is in the app's paste format (UTF-8 text):
#   @@ day 2026 3                 optional first line: the year and day it is for
#   --- Day 3: Foggy Forest ---   optional puzzle text, as plain text (blank line between paragraphs)
#   ...
#   @@ example 1 5                an example: expected answers of part 1 and part 2 ("-" if not known)
#   #.###                         its input, up to the next @@ line
# The link is BASE#p= followed by the text, deflate-raw compressed, base64url without padding.
# Build and run from the repo root:
#   nimony c --out:puzzleurl tools/puzzleurl.nim && ./puzzleurl day.txt
# Keep puzzle texts out of this public repo: AoC asks that they not be redistributed.
import std/[syncio, cmdline, strutils, base64]
import std/compress/gzip

proc main() {.raises.} =
  if paramCount() < 1:
    echo "usage: puzzleurl FILE [BASE]"
    quit 1
  let text = readFile(paramStr(1))
  let base = if paramCount() >= 2: paramStr(2) else: "https://pietroppeter.github.io/aoc-nimony/"
  var b = encode(compress(text, fmtRaw, 9), safe = true)
  while b.endsWith("="): b.setLen b.len - 1
  echo base & "#p=" & b

try:
  main()
except:
  echo "puzzleurl: cannot read the file"
  quit 1
