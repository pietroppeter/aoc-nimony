## title: pecan: Possum's parsers, in Nimony
## summary: Possum is Elias Mulhall's small language for parsing text into JSON, and I used it for Advent of Code 2024. pecan brings its parsers to Nimony as `std/pecan`, so the app can parse a puzzle input with no second tool. A tour in the order of Elias's own guide, then his Advent of Code walkthrough and my 2024 parsers, ported.
## tags: pecan, parsing, possum, nimony
## date: 2026-12-04
import std/[os, strutils]
import nimib
import tabelline, tabelline/nimib
import lib/post

nbInit
nbPost

const
  possum = "https://github.com/mulias/possum_parser_language"
  intro = "https://mulias.github.io/blog/possum-intro/"
  puzzling = "https://mulias.github.io/blog/puzzling-with-possum-pt1/"
  stdlibDoc = possum & "/blob/main/docs/stdlib.md"
  my2024 = "https://github.com/pietroppeter/advent-of-code-2024"
  forum = "https://forum.nim-lang.org/t/12614"
  src = "https://github.com/pietroppeter/aoc-nimony/blob/main/std/pecan.nim"

nbLede: """
In Advent of Code 2024 I parsed every input with [Possum](""" & possum & """), a tiny parsing
language by Elias Mulhall, a friend from the Recurse Center. It made parsing fun, and the
JSON it printed went straight into Nim types with jsony. This year I solve the puzzles in Nimony,
in [a phone app](../index.html) with no second tool to call. So I ported Possum's parsers to a
Nimony library: **pecan**, now in the app as `import std/pecan`.
"""

nbTldr: """
- **Possum** is a language of *parser combinators*: small parsers (`int`, `"mul("`, `nl`) glued
  with operators (`>`, `<`, `|`, `+`, `$`) and a standard library (`array_sep`, `find`,
  `table_sep`...). A program reads text and prints JSON.
- **pecan** keeps Possum's names and ideas, but a parser is a Nim value, `Parser[T]`, and gives a
  typed `T` (an `int`, a `seq`, your own object) instead of JSON. `show(p, text)` prints the result
  as JSON, so you can compare it with Possum's line for line.
- **Operators change shape:** Possum's `>` and `<` are `*>` and `<*` in pecan (Nim's `>` is
  a template for `<` with the arguments swapped). `|`, `+` and `$` stay, but `$` binds tighter
  in Nim, so it needs parentheses.
- **Possum's destructuring** (`int -> X & "," & int -> Y $ {"x": X, "y": Y}`) becomes a
  `parser(T):` block, with `take` and `match` steps and a Nim value at the end.
- **It runs in the app.** Every sample on this page was compiled to WebAssembly and run by the
  app itself, and each one has an *Open in the app* link. Getting there took two workarounds
  for Nimony bugs, described at the end.
"""

nbToc @[
  ("possum", "Possum, and why a Nimony version"),
  ("basics", "The basics: literals, ranges, greed and failure"),
  ("stdlib", "The standard library"),
  ("composing", "Composing parsers"),
  ("defining", "Defining parsers"),
  ("more", "A few more standard library parsers"),
  ("day1", "Puzzling with pecan: 2022 day 1"),
  ("day13", "Puzzling with pecan: 2022 day 13"),
  ("mine", "My 2024 parsers, ported"),
  ("app", "Using pecan in the app"),
  ("idiomatic", "A more idiomatic Nim API?"),
  ("reference", "Reference: every parser, with an example"),
  ("inside", "How pecan is built"),
  ("nimony", "What Nimony taught me on the way"),
  ("differences", "pecan and Possum: what differs"),
  ("name", "Why pecan"),
  ("sources", "Sources"),
]

nbNote(nkAside, """
This post follows the order of Elias's two articles, [Introducing Possum](""" & intro & """)
and [Puzzling with Possum](""" & puzzling & """): same steps, same examples where I could,
with pecan's version of each. Possum code is in gold boxes and was not run here. The Nimony
samples were compiled and run by the app (its wasm Nimony, in a headless browser); the inputs in
the Advent of Code chapters are made up in the puzzles' format, because puzzle texts and inputs
should not be republished.
""")

# ============================================================================================
nbChapter("possum", "Possum, and why a Nimony version")

nbText: """
Possum calls itself "a tiny text parsing language". A Possum program is a few named parsers and
one main parser; the `possum` command runs it on a text file and prints JSON. This is a whole
program, a puzzle input parser from my 2024 repository (day 1):
"""

nbOther("Possum", """
pair = record2_sep($"left", int, "   ", $"right", int)
array_sep(pair, nl)
""")

nbText: """
In 2024 my loop was: write `01.possum`, run `possum 01.possum input/01.txt > input/01.json`, then
read the JSON in Nim with [jsony](https://github.com/treeform/jsony)
(see the [repo](""" & my2024 & """) and [my post in the Nim forum](""" & forum & """)).
Two tools, one file format between them.

In the app there is no shell and no second binary: everything is Nimony compiled to WebAssembly
in the browser. Possum is written in Zig, so it can't come along. What I miss is not the
JSON, it's the way of writing parsers. Possum's ideas are parser combinators, and those fit
in a library. So pecan is a library, not a language: the parsers are Nim values, built with
procs and operators, and they give typed Nim values directly. No JSON step, no jsony.
"""

nbText: """
The same day-1 parser in pecan, run in the app on a made-up input:
"""
nbNimony "y24_01"

# ============================================================================================
nbChapter("basics", "The basics: literals, ranges, greed and failure")

nbText: """
A parser reads from the start of the text and either succeeds, with a value, or fails.
`show(p, text)` prints what `p` makes of `text` the way Possum would print it: the value as JSON,
or the error. The simplest parsers are strings. A string literal is a parser wherever pecan
expects one: it matches exactly that text and gives it back.
"""
nbNimony "literal"

nbText: """
Three rules from Possum are visible above. Parsers are **greedy** and start at the beginning:
they never skip input on their own. What is left after the match is **ignored** (so the empty
string always succeeds). And on **failure** you get an error. pecan's errors say the line and
column of the furthest point any parser reached, and what was expected there: in Possum's
words, a team of marsupials is still working on its error messages.
"""

nbText: """
**Ranges.** Possum's `"a".."z"` matches one character in a range, and `1..9` one integer in a
range. In pecan these are `charRange('a', 'z')` and `intRange(1, 9)`. Like Possum, an integer
range reads at most as many digits as its upper bound has, so `1..9` on `78` gives `7`.
"""
nbNimony "ranges"

# ============================================================================================
nbChapter("stdlib", "The standard library")

nbText: """
Possum's standard library has a parser for most small things, and pecan has the same names
in camelCase. Most of them need no parentheses: `alpha`, `integer`, `nl`. In pecan they are
templates, so you write them like values.

**Strings.** `anyChar` (Possum's `char`) reads one character; `alpha` one letter and `alphas`
several; `word` letters, digits, `_` and `-`; `token` anything up to whitespace. `many(p)` runs
`p` as long as it matches and joins the results.
"""
nbNimony "strings"

nbText: """
**Whitespace.** `space` and `spaces` for blanks on a line, `newline`/`nl` and `newlines`/`nls`
for line breaks, `whitespace`/`ws` for all of them together.
"""
nbNimony "whitespace"

nbText: """
**Numbers.** `digit` reads one numeral as a number, `integer` (Possum's `int`) a whole integer
with its sign. Possum's numbers are JSON numbers; pecan's `integer` is a Nim `int`, which is
**32 bits** in the app (wasm32), so use `integer64` when a value can pass two billion.
"""
nbNimony "numbers"

nbText: """
**Collections.** Possum's `array(elem)` is `arrayOf(elem)` in pecan (`array` is a type in Nim) and
gives a `seq`; `arraySep(elem, sep)` reads elements with a separator between them.
`objectSep(key, pairSep, value, sep)` gives a `Table`.
"""
nbNimony "collections"

# ============================================================================================
nbChapter("composing", "Composing parsers")

nbText: """
Possum composes parsers with infix operators. pecan has the same operations, but two of
Possum's symbols are taken in Nim:
"""

nbTable toTableData(@[
  (possum: "`p1 | p2`", pecan: "`p1 | p2`", does: "**or**: try `p1`, else `p2` from the same place"),
  (possum: "`p1 > p2`", pecan: "`p1 *> p2`", does: "**take right**: match both, keep `p2`"),
  (possum: "`p1 < p2`", pecan: "`p1 <* p2`", does: "**take left**: match both, keep `p1`"),
  (possum: "`p1 + p2`", pecan: "`p1 + p2`", does: "**merge**: match both, combine the values"),
  (possum: "`p $ V`", pecan: "`p $ v`", does: "**return**: match `p`, give `v`"),
  (possum: "`p -> P`", pecan: "`p.check(...)`, `parser(T):`", does: "**destructure**: test the value, or bind it"),
  (possum: "`p1 & p2`", pecan: "`p1 *> p2`, `parser(T):`", does: "**sequence**"),
  (possum: "`c ? p1 : p2`", pecan: "`cond(c, p1, p2)`", does: "**conditional**"),
]):
  tabHeader "Possum's operators in pecan"
  colsLabel:
    possum: "Possum"
    pecan: "pecan"
    does: "what it does"
  fmtMarkdown ["possum", "pecan", "does"]

nbNote(nkNim2, """
Why `*>`? In Nim `a > b` is a template that means `b < a`, so a `>` for parsers would run the
parsers in the wrong order. `*>` and `<*` are the names Haskell's parser libraries use for the
same thing: the arrow points at the value you keep.
""")

nbText: """
**Or.** Both sides must give the same type. When both fail, the error lists what each wanted.
"""
nbNimony "orelse"

nbText: """
**Take right and take left.** They skip the side the arrow points away from. A string works on
either side.
"""
nbNimony "take"

nbText: """
**Merge.** `+` matches both parsers and combines the values as Possum does: strings and seqs
are joined, numbers are added, booleans are or-ed. Possum's `null` merges with anything; in
pecan a skipped parser (see `skip` below) is a `Parser[Null]`, and `p + skip(q)` keeps `p`'s
value.
"""
nbNimony "merge"

nbText: """
**Return.** `p $ v` matches `p` and gives `v`, which can be any Nim value.
"""
nbNimony "returns"

nbNote(nkCareful, """
In Possum every operator has the same precedence and they read left to right. In Nim the first
character of an operator decides: `$` binds tightest, then `*` (so `*>`), then `+` and `|`, then
`<` (so `<*`). Possum's `"a" | "b" $ 7` means `("a" | "b") $ 7`; in Nim it reads as
`"a" | ("b" $ 7)`, which does not compile. When in doubt, add parentheses.
""")
nbNimony "precedence"

nbText: """
**Destructure.** Possum's `p -> Pattern` checks the parsed value against a pattern. pecan's typed
values do most of the checking already (an `integer` is always a number), and the rest is
`check` with a Nim test:
"""
nbNimony "check"

nbText: """
The other half of destructuring is **binding**: in Possum, `int -> Left` names the value so
that a later `$` can build something from it. Elias's example, a parser for `12 + 99`:
"""

nbOther("Possum", """
int   -> Left  & ws &
token -> Op    & ws &
int   -> Right $
{"left": Left, "op": Op, "right": Right}
""")

nbText: """
pecan does this with a **parser block**. `parser(T):` makes a `Parser[T]` from steps:
`take p` runs `p` and gives its value (Possum's `-> Name`), `match p` runs `p` and drops it
(Possum's `&`), and the last line is the result (Possum's `$`). If a step fails the whole block
fails and goes back to where it started. `show` prints any object as a JSON object of its fields.
"""
nbNimony "blocks"

nbText: """
Last, Possum can use a parsed value to pick the next parser (`int -> N & tuple(char, N)`).
In pecan that is `andThen`: here the number before the colon says how many letters follow.
"""
nbNimony "andthen"

# ============================================================================================
nbChapter("defining", "Defining parsers")

nbText: """
In Possum, `name = parser` defines a named parser. In pecan it is a `let`, or a `proc` that
returns a `Parser` when it needs parameters. This is Elias's `field` example:
"""
nbOther("Possum", """
field = alphas > "=" > int
array_sep(field, ws)
""")
nbNimony "named"

nbText: """
Possum parsers can refer to themselves, and to parsers defined later. A Nim `let` can't use
itself, so in pecan a recursive parser is a `proc`, and the recursive call goes through
`lazy(...)`, which builds the parser the first time it runs. (Without `lazy`, building the parser
would call itself forever.) Elias's nested pairs, `{{1;{5;7}};{12;3}}`:
"""
nbOther("Possum", """
int_or_tuple = int | tuple
tuple = "{" & int_or_tuple -> A & ";" & int_or_tuple -> B & "}" $ [A, B]
int_or_tuple
""")
nbNimony "recursive"

nbText: """
The result needs a Nim type that can hold either a number or a pair: here an object with a
`seq` of children. A recursive type has to go through a `seq` or a `ref`, and in Nimony a `ref`
is not nil by default, so an object with a `seq` is the simpler choice.

The `toJson` proc is only for `show`: by itself `show` would print every field of a `Tree`
(`{"leaf": false, "value": 0, "kids": [...]}`), and this one prints a leaf as its number and a
pair as an array, as Possum does. Parsing never needs it; your own objects print by themselves.
"""

# ============================================================================================
nbChapter("more", "A few more standard library parsers")

nbText: """
**maybe and skip.** `maybe(p)` never fails: it gives `p`'s value, or the empty value of its type
(Possum gives `null`; pecan gives `0`, `""` or `@[]`, which merge the same way). `skip(p)` matches
`p` and forgets the value.
"""
nbNimony "maybeskip"

nbText: """
**The end.** Since text after a match is ignored, `endOfInput` (Possum's `end`) checks that
nothing is left, and `input(p)` also trims surrounding whitespace.
"""
nbNimony "ending"

nbText: """
**find.** `find(p)` skips characters until `p` matches; `findAll(p)` collects every match in
the rest of the text. The last line is the shape of 2024 day 3.
"""
nbNimony "finding"

nbText: """
**Tables.** Possum's `table_sep(elem, sep, row_sep)` is `rows(elem, colSep, rowSep)` today
(Possum renamed it too), with `columns` for the transpose and `rowsPadded` to even out short rows.
"""
nbNimony "tables"

# ============================================================================================
nbChapter("day1", "Puzzling with pecan: 2022 day 1")

nbText: """
Now Elias's [Puzzling with Possum](""" & puzzling & """), step by step. In 2022 day 1 each elf
lists the calories of the snacks they carry, one per line, with a blank line between elves.
Elias's advice: start with the first bit of meaningful data, then grow the parser. The first
thing is an integer:
"""
nbNimony "d1_int"

nbText: """
One elf is integers separated by newlines. `arraySep` stops at the blank line, because the
second newline is not followed by an integer:
"""
nbNimony "d1_one"

nbText: """
All elves: the same parser, separated by one or more newlines.
"""
nbNimony "d1_all"

nbText: """
An array of arrays is common enough to have its own name, and `nl + nl` says exactly two
newlines (the merge of two strings):
"""
nbNimony "d1_rows"

nbOther("Possum", """
table_sep(int, nl, nl+nl)
""")

nbText: """
The result is a `seq[seq[int]]`: in the app the puzzle can start right there, with no JSON in
between.
"""

# ============================================================================================
nbChapter("day13", "Puzzling with pecan: 2022 day 13")

nbText: """
Day 13 has pairs of packets, a blank line between pairs. A packet is a list of integers and
other packets, like `[[1],[2,3,4]]`. Again we start small: skip the bracket, read an integer.
"""
nbNimony "d13_first"

nbText: """
Keep the inside of the brackets:
"""
nbNimony "d13_line"

nbText: """
Elias's pop quiz: why does this parse only the first pair?
"""
nbNimony "d13_flat"

nbText: """
Because the second pair starts with a nested list, `[[9],...`, where the parser expects an
integer. A packet can contain packets, so the parser has to contain itself. In pecan that is a
`proc` and `lazy`, and a Nim type for "an integer or a list of packets":
"""
nbNimony "d13_nested"

nbText: """
The first line works. The second shows Elias's next bug: an empty packet `[]` stops the parser,
because `arraySep` needs at least one element (a safe default: a parser that may match nothing
can loop forever). `maybeArraySep` allows zero:
"""
nbNimony "d13_empty"

nbText: """
Finally Elias gives each pair a `left` and a `right`, with `record2_sep`. In pecan a record is a
Nim object, built by a parser block:
"""
nbOther("Possum", """
packet = json_array(int | packet)
pair = record2_sep($"left", packet, nl, $"right", packet)
array_sep(pair, nl+nl)
""")
nbNimony "d13_pairs"

nbNote(nkAside, """
Elias also swaps his packet parser for Possum's built-in `json` parsers, since packets happen to
be JSON. pecan has no JSON parser (yet): in Nimony the `std/json` module would give a `JsonNode`,
not your own type.
""")

# ============================================================================================
nbChapter("mine", "My 2024 parsers, ported")

nbText: """
These are the Possum parsers from my [2024 repository](""" & my2024 & """), each with its pecan
version. The inputs are made up, in the puzzles' formats.

**Day 2**, a report per line:
"""
nbOther("Possum", """
report = array_sep(int, " ")
array_sep(report, nl)
""")
nbNimony "y24_02"

nbText: """
**Day 3**, the `mul(a,b)` hidden in noise:
"""
nbOther("Possum", """
op = "mul(" > tuple2_sep(int, ",", int) < ")"
array(find(op))
""")
nbNimony "y24_03"

nbText: """
and part 2, with `do()` and `don't()`, as objects with an `op` and its `args`:
"""
nbOther("Possum", """
mul = "mul(" > tuple2_sep(int, ",", int) -> Args < ")" $ {"op": "mul", "args": Args}
do = "do()" $ {"op": "do", "args": []}
dont = "don't()" $ {"op": "dont", "args": []}
array(scan(mul | do | dont))
""")
nbNimony "y24_03b"

nbText: """
**Day 5**, rules, a blank line, updates:
"""
nbOther("Possum", """
input
rule = tuple2_sep(int, "|", int)
rules = array_sep(rule, nl)
update = array_sep(int, ",")
updates = array_sep(update, nl)
input = record2_sep($"rules", rules, nl + nl, $"updates", updates)
""")
nbNimony "y24_05"

nbText: """
**Day 7**, where the test values do not fit in 32 bits, so `integer64`:
"""
nbOther("Possum", """
array_sep(equation, nl)
equation = record2_sep($"test", int, ": ", $"numbers", numbers)
numbers = array_sep(int, " ")
""")
nbNimony "y24_07"

nbText: """
**Day 13**, claw machines. This one already used Possum's destructuring, so it maps to parser
blocks one to one:
"""
nbOther("Possum", """
array_sep(machine, nl + nl)
machine = buttonA -> A & nl & buttonB -> B & nl & prize -> P $ {"buttA": A, "buttB": B, "prize": P}
button = ": X+" & int -> Dx & ", Y+" & int -> Dy $ {"x": Dx, "y": Dy}
buttonA = "Button A" & button
buttonB = "Button B" & button
prize = "Prize: X=" & int -> X & ", Y=" & int -> Y $ {"x": X, "y": Y}
""")
nbNimony "y24_13"

nbText: """
**Day 14**, robots with a position and a velocity:
"""
nbOther("Possum", """
array_sep(robot, nl)
robot = record2_sep($"pos", pos, " ", $"vel", vel)
vel = "v=" > xy
pos = "p=" > xy
xy = record2_sep($"x", int, ",", $"y", int)
""")
nbNimony "y24_14"

# ============================================================================================
nbChapter("app", "Using pecan in the app")

nbText: """
`std/pecan` is precompiled with the rest of the app's standard library, so `import std/pecan` costs
nothing at compile time. With `std/aoc`, `input()` is the puzzle input (or the example, with
**Test**), and `parse(p, text)` gives the value or, on failure, prints where it stopped and raises
`SyntaxError` (which `run` reports). This is 2024 day 2, part 1, on a made-up input:
"""
nbNimony "inapp"

nbText: """
Two habits help on a phone. Write the parser first and look at it with `echo show(p, input())`
before solving anything. And wrap it in `input(...)` once it works, so a parser that stops early
fails loudly instead of quietly dropping the rest of the input.
"""

# ============================================================================================
nbChapter("idiomatic", "A more idiomatic Nim API?")

nbText: """
pecan's first goal was to feel like Possum, so its names and operators are Possum's. But how
would a Nim programmer who never met Possum write the same thing? Here is one input, 2024 day 14
(a robot's position and velocity per line), in four styles, from most Possum to most Nim.

**1. Possum-style.** Operators and parser blocks, as in the rest of this post. Compact, and close
to the Possum original; `*>`, `<*` and `$` have to be learned, and their precedence is Nim's.
"""
nbNimony "idiom_possum"

nbText: """
**2. Words instead of operators.** Nim code tends to read as method calls: `p.after("p=")`,
`p.sepBy(nl)`, `pairOf(a, ",", b)`, `p.into(f)`. Each is a one-line wrapper over pecan, defined at
the top of the sample. It reads left to right with no precedence to remember, at the cost of
longer lines, and the types are built with procs (`vec`, `robot`) instead of a block.
"""
nbNimony "idiom_words"

nbText: """
**3. Scanning by hand.** The idiom of Nim's own `std/parseutils` and `std/strscans`: a cursor
and calls that read something and return `bool`, chained with `and`. No closures and no
combinators to learn, ordinary control flow (a `for` over lines, an `if` per line), and pecan's
parsers still do the reading (`s.get(integer, v.x)`) and its error messages still work.
pecan now has the three procs this needs: `initScan`, `lit` and `get` (plus `atEnd`).
"""
nbNimony "idiom_scan"

nbText: """
**4. No parser.** For many Advent of Code inputs a parser is more than needed: `ints(line)`
from the app's `std/aoc` takes every integer on a line, signs included.
"""
nbNimony "idiom_ints"

nbText: """
What I take from this:

- **The parser block is already the idiomatic part.** `take`, `match` and a Nim value at the end
  is how Nim reads: style 3 is the same thing written out, and styles 1 and 2 use it or could.
- **Operators are Possum's charm, and Nim's weak spot.** Precedence by first character makes
  `*>`, `<*`, `|` and `$` subtle together. If pecan grows beyond a Possum port, the word forms
  (`after`, `before`, `between`, `sepBy`, `into`) are worth adding next to the operators, not
  instead of them.
- **Names.** `arraySep` and `tuple2Sep` are Possum's; a Nim library would say `sepBy` and
  `pairOf`, and give `seq` and objects rather than "arrays" and "records".
- **Scanning by hand scales down, combinators scale up.** For a line of numbers, style 3 or 4;
  for nested packets (2022 day 13) or a grammar, combinators and `lazy` recursion pay off.
"""

# ============================================================================================
nbChapter("reference", "Reference: every parser, with an example")

nbText: """
Every parser and combinator in pecan, with its Possum name (when it has one), what it does, and
an example: the code passed to `show`, and what the app printed. All the examples ran in one
program, [`reference.nim`](https://github.com/pietroppeter/aoc-nimony/blob/main/blog/snippets/pecan/reference.nim).
"""

block reference:
  let dir = nb.snippetDir
  let code = readFile(dir / "reference.nim").splitLines
  let outLines = readFile(dir / "reference.out").strip(leading = false).splitLines
  var outs: seq[string] = @[]
  var i = 0
  while i < outLines.len:
    if outLines[i].startsWith("Parse error") and i + 2 < outLines.len:
      outs.add outLines[i].replace("Parse error at line 1, ", "error: ")   # the caret lines are left out
      i += 3
    else:
      outs.add outLines[i]
      inc i
  type Row = tuple[pecan, possum, does, example, gives: string]
  var sections: seq[(string, seq[Row])] = @[]
  var pending: seq[string] = @[]
  var k = 0
  var j = 0
  while j < code.len:
    let l = code[j]
    if l.startsWith("#|"):
      pending = l[2 .. ^1].split(" | ")
      inc j
      # the example: the next `echo show(...)`, or a `let` block ending in one
      var ex: seq[string] = @[]
      while j < code.len and not code[j].startsWith("echo "):
        ex.add code[j].strip
        inc j
      ex.add code[j][5 .. ^1]
      inc j
      let sec = pending[0].strip
      if sections.len == 0 or sections[^1][0] != sec: sections.add (sec, newSeq[Row]())
      let gives = if k < outs.len: outs[k] else: "?"
      inc k
      sections[^1][1].add (pecan: pending[1].strip, possum: pending[2].strip, does: pending[3].strip,
        example: "`" & ex.join("; ") & "`", gives: "`" & gives & "`")
    else:
      inc j
  if k != outs.len: quit "reference: " & $k & " examples but " & $outs.len & " outputs"
  for (sec, rows) in sections:
    nbTable toTableData(rows):
      tabHeader sec
      colsLabel:
        pecan: "pecan"
        possum: "Possum"
        does: "what it does"
        example: "example"
        gives: "gives"
      fmtMarkdown ["pecan", "possum", "does", "example", "gives"]

# ============================================================================================
nbChapter("inside", "How pecan is built")

nbText: """
The whole library is [one file](""" & src & """) of about 750 lines. A parser is an object holding
one closure:
"""
nbSource """
type
  Scan* = object
    text*: string
    pos*: int        # where the next parser starts
    far*: int        # the furthest position where a parser failed
    want*: string    # what was expected there

  Parser*[T] = object
    run*: proc (s: var Scan; res: var T): bool {.closure.}
"""

nbText: """
`run` returns `true` and writes the value into `res`, or returns `false` and leaves `pos` where it
was. Every failure also records itself in `far` and `want` if it got further than any failure
before, and that is the error message: in a parser with choices, the furthest failure is almost
always the real one.

Combinators are procs that take parsers and return a new closure. Take left, for instance:
"""
nbSource """
proc takeLeft[A, B, N](a: Parser[A]; b: B; sb: Parser[N]): Parser[A] {.untyped.} =
  result = Parser[A](run: proc (s: var Scan; res: var A): bool {.closure.} =
    let start = s.pos
    var y = default(N)
    if a.run(s, res) and sb.run(s, y): return true
    s.pos = start
    result = false)

proc `<*`*[A, B](a: Parser[A]; b: B): Parser[A] {.untyped.} =
  takeLeft(a, b, skip(b))
"""

nbText: """
The right side can be a parser or a plain string: `skip` has an overload for each, and turns
either into a `Parser[Null]`. Merge is a set of `merge` overloads (strings join, numbers add,
seqs concatenate, `Null` does nothing), and `many`, `manySep` and `+` call whichever fits `T`.

The parser block is a template. It builds the closure and defines two small templates inside
it, `take` and `match`, so that a failed step can `return false` from the closure:
"""
nbSource """
template parser*(T, body: untyped): untyped =
  Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    template take(p: untyped): untyped {.inject.} =
      let pp = asParser(p)
      var v = default(typeof(valueOf(pp)))
      if not runOn(pp, s, v):
        s.pos = start
        return false
      v
    template match(p: untyped) {.inject.} =
      discard take(p)
    res = (block:
      body)
    result = true)
"""

nbText: """
And `show` is `tryParse` plus a family of `toJson` overloads (strings, numbers, `seq`, pecan's
tuples, `Table`, and any object, through `fieldPairs`). A type that should print differently,
like the trees above, gets its own `toJson`, which wins over the generic one.
"""

# ============================================================================================
nbChapter("nimony", "What Nimony taught me on the way")

nbText: """
pecan is my first real generic library in Nimony, and most of the lessons came from the
places where Nimony is not Nim 2.

- **Closures are explicit.** A proc that captures must say `{.closure.}`, and so must the type of
  the field that stores it. Nim 2 infers both.
- **Generics are checked.** By default a generic body is type-checked against its constraints,
  so `default(T)` or `merge(res, x)` with an unconstrained `T` do not compile. pecan marks its
  generics `{.untyped.}`, which checks them when they are used, like Nim 2.
- **Converters and closures.** `"abc"` turns into a parser through a `converter`, which Nimony
  treats as having no side effects; making a closure counts as one, so the body needs
  `{.cast(noSideEffect).}`. And converters are not used when inferring a generic parameter, which
  is why `*>` and friends take any `B` and turn it into a parser with `skip`.
- **Zero-argument templates** can be used without parentheses: that is how `integer` and `nl`
  look like values.
- **A parser block's `take` and `match`** need `{.inject.}`, and the module needs
  `{.feature: "untyped".}`.
"""

nbNote(nkCareful, """
**Two Nimony bugs** showed up, both worked around in pecan, not yet reported upstream.

1. `nimony c` was happy, but the WebAssembly backend stopped with *"jorogumo: cannot take the
   address of `nil`"*. The cause: when a closure inside a **generic** proc captures a value of a
   **concrete** `Parser[X]` type, the closure environment fills that field with a plain `nil`
   instead of an empty closure (a pair of pointers). It bites only when that `Parser[X]` type
   is also used elsewhere in the program, so small tests pass and bigger programs fail. A
   `Parser[N]` with a generic `N` is fine, so every helper that captures a skipped separator takes
   it as `Parser[N]`, and `lazy` keeps its state in a `ref` object passed as a generic parameter.
2. A closure parameter of an anonymous tuple type, `res: var (A, B)`, fails Nimony's post-sem
   validator (*"got expr, expected type"*). Named tuples, `tuple[a: A, b: B]`, work, which is
   why pecan's pairs have fields `a` and `b`.
""")

# ============================================================================================
nbChapter("differences", "pecan and Possum: what differs")

nbText: """
- **Types instead of JSON.** pecan's results are Nim values. That removes the JSON step, but you
  write the types: Possum's `$ {"x": X}` becomes a Nim object. Possum's dynamic features (merging
  values of different types, `null` everywhere) are compile-time errors or empty values instead.
- **No value language.** Possum has value functions (`Array.Map`, `Num.Add`...) and patterns with
  arithmetic (`p -> (N + 1)`). In pecan that is just Nim: `map`, `check`, and the code after
  parsing.
- **Bytes, not code points.** `anyChar` reads one byte. Advent of Code inputs are ASCII, so this
  has not mattered yet.
- **Missing parts:** Possum's `json`, `toml` and `ast` modules (including its operator-precedence
  parser), floats, `as_number`, `p * 1..3` ranges of repeats (`p * 3` works), and the `@input`
  position builtins.
- **Errors:** pecan says where and what it expected, with the line and a caret.
"""

# ============================================================================================
nbChapter("name", "Why pecan")

nbText: """
**pecan** = **P**arser **C**ombinators in **N**im, and a nut, which is the sort of thing a possum
forages for. Other names on the list were *numbat* (another small Australian marsupial, with
*nim* hiding in it), *nibble* (it eats the input a bit at a time), *pouch*, *quoll* and the Italian
*ghiro* (dormouse).
"""

# ============================================================================================
nbChapter("sources", "Sources")

nbText: """
- Possum: [mulias/possum_parser_language](""" & possum & """), its
  [standard library reference](""" & stdlibDoc & """), and Elias Mulhall's posts
  [Introducing Possum](""" & intro & """) (June 2024) and
  [Puzzling with Possum, part 1](""" & puzzling & """) (November 2024).
- My Advent of Code 2024 with Possum and Nim: [pietroppeter/advent-of-code-2024](""" & my2024 & """),
  and [Advent of Nim 2024](""" & forum & """) in the Nim forum.
- pecan: [std/pecan.nim](""" & src & """) in this repository. The samples are in
  `blog/snippets/pecan/`, each with the output the app gave (`.out`) and its link (`.url`).
- Nimony at `51aa83ad`, as built for the app.
"""

nbSave
