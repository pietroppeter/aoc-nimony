## Nimony AoC: the app's logic and views, compiled to JavaScript by Nimony
## (`nimony j --browser st.nim`). The page's small JS host (`H` in index.html)
## owns the DOM events, the editor's keys and the compile/run workers; every
## view here is built as HTML text and handed over with `setHtml`.

{.feature: "assumeSync".}  # one thread: the event handlers share the app state

import std/[syncio, strutils]

# ---- the host ---------------------------------------------------------------

proc hArg(): string {.importjs: "H.arg".}
proc hGet(key: cstring): string {.importjs: "H.get(#)".}
proc hSetRaw(key, val: cstring) {.importjs: "H.set(#, #)".}
proc setHtmlRaw(id, html: cstring) {.importjs: "H.html(#, #)".}
proc setTextRaw(id, s: cstring) {.importjs: "H.text(#, #)".}
proc setValueRaw(id, s: cstring) {.importjs: "H.value(#, #)".}
proc getValue(id: cstring): string {.importjs: "H.getValue(#)".}
proc showTabRaw(name: cstring) {.importjs: "H.tab(#)".}
proc runRaw(code, ids, mode: cstring) {.importjs: "H.run(#, #, #)".}
proc gotoLine(line, col: int) {.importjs: "H.gotoLine(#, #)".}
proc stdList(): string {.importjs: "H.stdList()".}
proc stdSrc(path: cstring): string {.importjs: "H.stdSrc(#)".}
proc scrollToId(id: cstring) {.importjs: "H.scrollTo(#)".}
proc shareRaw(text: cstring) {.importjs: "H.share(#)".}
proc showRaw(id: cstring; on: bool) {.importjs: "H.show(#, #)".}
proc clearHash() {.importjs: "H.clearHash()".}
proc pendingHtml(): string {.importjs: "H.pending.html".}
proc pendingInput(): string {.importjs: "H.pending.input".}
proc preText(k: int): string {.importjs: "H.preText(#)".}
proc decoratePuzzle() {.importjs: "H.decoratePuzzle()".}
proc pendingExamples(): string {.importjs: "H.pending.examples".}
proc nowYear(): int {.importjs: "new Date().getFullYear()".}
proc nowDay(): int {.importjs: "((d) => d.getMonth() === 11 ? Math.min(d.getDate(), 25) : 1)(new Date())".}

template toJs(s: string): cstring = (var tmp = s; toCString(tmp))
proc hSet(key, val: string) = hSetRaw(toJs(key), toJs(val))
proc setHtml(id, html: string) = setHtmlRaw(toJs(id), toJs(html))
proc setText(id, s: string) = setTextRaw(toJs(id), toJs(s))
proc setValue(id, s: string) = setValueRaw(toJs(id), toJs(s))
proc showTab(name: string) = showTabRaw(toJs(name))
proc show(id: string; on: bool) = showRaw(toJs(id), on)

# ---- small helpers ----------------------------------------------------------

proc esc(s: string): string =
  result = ""
  for c in s:
    case c
    of '&': result.add "&amp;"
    of '<': result.add "&lt;"
    of '>': result.add "&gt;"
    of '"': result.add "&quot;"
    else: result.add c

proc toInt(s: string; default = 0): int =
  ## a non-raising parseInt for the host's small numbers
  result = 0
  var i = 0
  var neg = false
  if s.len > 0 and s[0] == '-':
    neg = true
    inc i
  if i >= s.len: return default
  while i < s.len and s[i] in {'0'..'9'}:
    result = result * 10 + (ord(s[i]) - ord('0'))
    inc i
  if neg: result = -result

proc after(s, prefix: string): string =
  result = if s.startsWith(prefix): s.substr(prefix.len) else: ""

proc word(s: string; n: int): string =
  ## the n-th space separated word of `s`
  result = ""
  var k = 0
  for w in s.split(' '):
    if k == n: return w
    inc k

proc restAfterWords(s: string; n: int): string =
  ## what follows the first `n` words of `s`
  result = ""
  var i = 0
  var k = 0
  while i < s.len and k < n:
    if s[i] == ' ': inc k
    inc i
  result = s.substr(i)

# ---- Nim highlighting ---------------------------------------------------------

const keywords = ["addr", "and", "as", "asm", "bind", "block", "break", "case", "cast",
  "concept", "const", "continue", "converter", "defer", "discard", "distinct", "div", "do",
  "elif", "else", "end", "enum", "except", "export", "finally", "for", "from", "func", "if",
  "import", "in", "include", "interface", "is", "isnot", "iterator", "let", "macro", "method",
  "mixin", "mod", "nil", "not", "notin", "object", "of", "or", "out", "proc", "ptr", "raise",
  "ref", "return", "shl", "shr", "static", "template", "try", "tuple", "type", "using", "var",
  "when", "while", "xor", "yield", "result", "true", "false"]

proc isKeyword(w: string): bool =
  result = false
  for k in keywords:
    if k == w: return true

proc span(cls, text: string): string = "<span class=\"" & cls & "\">" & esc(text) & "</span>"

proc highlight(src: string): string =
  ## Nim source as HTML with `k` keyword, `s` string, `c` comment, `n` number,
  ## `t` type-like, `f` routine name and `p` pragma spans.
  result = ""
  var i = 0
  var lastWord = ""
  while i < src.len:
    let c = src[i]
    if c == '#':
      var j = i
      while j < src.len and src[j] != '\n': inc j
      result.add span("c", src.substr(i, j - 1))
      i = j
    elif c == '"':
      var j = i + 1
      let triple = i + 2 < src.len and src[i + 1] == '"' and src[i + 2] == '"'
      if triple:
        j = i + 3
        while j < src.len and not (j + 2 < src.len and src[j] == '"' and src[j + 1] == '"' and src[j + 2] == '"'): inc j
        j = min(j + 3, src.len)
      else:
        while j < src.len and src[j] != '"' and src[j] != '\n':
          if src[j] == '\\': inc j
          inc j
        if j < src.len and src[j] == '"': inc j
      result.add span("s", src.substr(i, j - 1))
      i = j
    elif c == '\'' and i + 2 < src.len and (src[i + 2] == '\'' or (src[i + 1] == '\\' and i + 3 < src.len and src[i + 3] == '\'')):
      let j = if src[i + 1] == '\\': i + 4 else: i + 3
      result.add span("s", src.substr(i, j - 1))
      i = j
    elif c in {'0'..'9'}:
      var j = i
      while j < src.len and src[j] in {'0'..'9', 'a'..'f', 'A'..'F', 'x', 'X', '_', '.', '\''}:
        if src[j] == '.' and j + 1 < src.len and src[j + 1] == '.': break
        inc j
      result.add span("n", src.substr(i, j - 1))
      i = j
    elif c in {'a'..'z', 'A'..'Z', '_'}:
      var j = i
      while j < src.len and src[j] in {'a'..'z', 'A'..'Z', '0'..'9', '_'}: inc j
      let w = src.substr(i, j - 1)
      if isKeyword(w): result.add span("k", w)
      elif lastWord in ["proc", "func", "iterator", "template", "macro", "method", "converter"]:
        result.add span("f", w)
      elif c in {'A'..'Z'} or w in ["int", "int64", "int32", "uint", "float", "string", "char", "bool", "seq", "set", "array", "openArray", "auto", "untyped", "typed"]:
        result.add span("t", w)
      else: result.add esc(w)
      lastWord = w
      i = j
    elif c == '{' and i + 1 < src.len and src[i + 1] == '.':
      var j = i
      while j < src.len and not (src[j] == '.' and j + 1 < src.len and src[j + 1] == '}') and src[j] != '\n': inc j
      j = min(j + 2, src.len)
      result.add span("p", src.substr(i, j - 1))
      i = j
    else:
      if c notin {' ', '\t'}: lastWord = ""
      result.add esc($c)
      inc i
  result.add "\n"

# ---- days, files, storage -------------------------------------------------------

type Sym = object
  kind, name, sig, doc: string
  line: int

type
  Note = object
    line: int
    by, text: string
  Shared = object
    ## code someone shared with a link: read only, with notes on its lines
    by: string
    year, day: int
    code: string
    notes: seq[Note]
  Mode = enum mTest, mInput
  Case = object
    ## one run of the compiled program: an example, or the puzzle input
    name, input: string      # input: the id of the textarea it reads
    exp1, exp2: string       # the ids of its expected answers
    output, err: string
    exitCode, runMs: int
    done: bool
  App = object
    year, day: int
    tab: string
    loaded: bool
    loadText: string
    running: bool
    mode: Mode
    compileText: string
    compileOk: bool
    compileMs: int
    cases: seq[Case]
    cur: int                       # the case now running
    examples: int                  # how many examples this day has
    stdPath: string
    stdIndex: seq[(string, Sym)]   # module path, symbol
    viewing: bool                  # showing a shared link instead of the editor
    view: Shared
    linkNotes: int                 # how many of view.notes came with the link
    noteLine: int                  # the line whose note composer is open, or 0
    puzzleOpen: bool               # the puzzle panel under the header

var st = App(year: 2026, day: 1, tab: "code", loaded: false, loadText: "Loading Nimony…",
              running: false, mode: mTest, compileText: "", compileOk: true,
              compileMs: 0, cases: @[], cur: 0, examples: 1, stdPath: "",
              stdIndex: @[], viewing: false,
              view: Shared(by: "", year: 0, day: 0, code: "", notes: @[]), linkNotes: 0, noteLine: 0, puzzleOpen: false)

proc key(field: string): string = "aoc-nimony/" & $st.year & "/" & $st.day & "/" & field

const starter = """import std/[syncio, strutils, sequtils, tables, sets, aoc]

# Advent of Code DAY, in Nimony. `lines()` reads input.txt: the example
# when you tap Test, your puzzle input when you tap Input.
# `int` is 32 bits on this target: use int64 for big answers.

type
  ParseInput = seq[string] # what `parse` reads: see the options in `solve`
  PuzzleInput = seq[int]   # what `parse` makes of the input: change it for the day
  PuzzleOutput = int       # the answers: int64 when they get big, string if needed

proc parse(data: ParseInput): PuzzleInput =
  result = @[]
  for line in data:
    for x in ints(line): result.add x

func solve1(p: PuzzleInput): PuzzleOutput =
  result = 0
  for x in p: result += x

func solve2(p: PuzzleInput): PuzzleOutput =
  result = 0

proc solve() {.raises.} =
  # parse lines()   one string per line          (ParseInput = seq[string])
  # parse grid()    rows of a grid, g[y][x]      (ParseInput = seq[string])
  # parse blocks()  paragraphs, split on blanks  (ParseInput = seq[string])
  # parse input()   the whole text               (ParseInput = string)
  let p = parse lines()
  answer 1, p.solve1
  answer 2, p.solve2

run solve
"""

proc code(): string =
  result = hGet(toJs(key("code")))
  if result.len == 0: result = starter.replace("DAY", $st.day)

proc dayTitle(): string = "Day " & $st.day

# ---- views ------------------------------------------------------------------------

proc renderHeader() =
  setText("day-label", dayTitle())
  setText("year-label", $st.year)

proc renderHighlight() =
  setHtml("hl", highlight(getValue("editor")))

# Example i keeps the ids (and storage keys) of the single example of before for i = 1:
# in-example, exp1, exp2; then in-example-2, exp1-2, exp2-2 and so on.
proc exId(base: string; i: int): string = (if i == 1: base else: base & "-" & $i)
proc exKey(field: string; i: int): string = key(if i == 1: field else: field & "." & $i)

proc renderExamples(vals: seq[(string, string, string)]) =
  ## the example cards, filled with `vals` (input, expected 1, expected 2)
  var h = ""
  let n = vals.len
  for i in 1 .. n:
    let (inp, e1, e2) = vals[i - 1]
    h.add "<div class=\"card\"><h2>Example" & (if n > 1: " " & $i else: "") & " <small id=\"" & exId("st-example", i) &
      "\">empty</small></h2>"
    if i == 1:
      h.add "<p class=\"hint\">Paste the puzzle's example. <b>Test</b> runs your code with it as <code>input.txt</code>" &
        (if n > 1: ", then with each other example." else: ".") & "</p>"
    h.add "<textarea id=\"" & exId("in-example", i) & "\" spellcheck=\"false\" wrap=\"off\" data-save aria-label=\"Example " &
      $i & " input\">" & esc(inp) & "</textarea>" &
      "<div class=\"exp\"><label>Expected part 1<input id=\"" & exId("exp1", i) & "\" data-save inputmode=\"numeric\" autocomplete=\"off\" value=\"" &
      esc(e1) & "\"></label><label>Expected part 2<input id=\"" & exId("exp2", i) & "\" data-save inputmode=\"numeric\" autocomplete=\"off\" value=\"" &
      esc(e2) & "\"></label></div>"
    if n > 1: h.add "<p class=\"exrow\"><button class=\"inline\" data-act=\"delexample " & $i & "\">Remove example " & $i & "</button></p>"
    h.add "</div>"
  h.add "<p class=\"exrow\"><button class=\"inline\" data-act=\"addexample\">+ Add another example</button></p>"
  setHtml("examples", h)

proc exampleValues(): seq[(string, string, string)] =
  result = @[]
  for i in 1 .. st.examples:
    result.add (getValue(toJs(exId("in-example", i))), getValue(toJs(exId("exp1", i))), getValue(toJs(exId("exp2", i))))

proc renderPuzzle()
proc loadDay() =
  setValue("editor", code())
  st.examples = max(1, toInt(hGet(toJs(key("examples"))), 1))
  var vals: seq[(string, string, string)] = @[]
  for i in 1 .. st.examples:
    vals.add (hGet(toJs(exKey("example", i))), hGet(toJs(exKey("exp1", i))), hGet(toJs(exKey("exp2", i))))
  renderExamples(vals)
  setValue("in-input", hGet(toJs(key("input"))))
  setValue("ans1", hGet(toJs(key("ans1"))))
  setValue("ans2", hGet(toJs(key("ans2"))))
  renderHeader()
  renderHighlight()
  renderPuzzle()
  hSet("aoc-nimony/last", $st.year & " " & $st.day)

proc saveAll() =
  hSet(key("code"), getValue("editor"))
  hSet(key("input"), getValue("in-input"))
  hSet(key("examples"), $st.examples)
  for i in 1 .. st.examples:
    hSet(exKey("example", i), getValue(toJs(exId("in-example", i))))
    hSet(exKey("exp1", i), getValue(toJs(exId("exp1", i))))
    hSet(exKey("exp2", i), getValue(toJs(exId("exp2", i))))
  for f in ["ans1", "ans2"]:
    hSet(key(f), getValue(toJs(f)))

proc inputStats(id, statId: string) =
  let s = getValue(toJs(id))
  if s.len == 0: setText(statId, "empty")
  else:
    var lines = 1
    for c in s:
      if c == '\n': inc lines
    if s[s.len - 1] == '\n': dec lines
    setText(statId, $lines & " lines · " & $s.len & " chars")

proc allStats() =
  for i in 1 .. st.examples: inputStats(exId("in-example", i), exId("st-example", i))
  inputStats("in-input", "st-input")


# ---- the puzzle text: pasted from adventofcode.com, or imported by a bookmark ----------------
# Paste: on the AoC page Select all, Copy, then paste here; the host parses the copied page
# (HTML when the browser gives it, plain text otherwise) and sanitises it before we see it.
# Bookmark: it runs on the AoC page, takes its article(s) and, when logged in, your input, and
# opens the GitHub Pages copy of this app with them deflated into `#aoc=`.

const bookmarklet = """javascript:(async()=>{const m=location.pathname.match(/^\/(\d+)\/day\/(\d+)/);if(!m){alert('Open an Advent of Code puzzle page first');return}const html=[...document.querySelectorAll('article.day-desc')].map(e=>e.outerHTML).join('');let input='';try{const r=await fetch(m[0]+'/input');if(r.ok)input=await r.text()}catch(e){}const z=new Response(new Blob([new TextEncoder().encode(JSON.stringify({y:+m[1],d:+m[2],html,input}))]).stream().pipeThrough(new CompressionStream('deflate-raw')));const b=new Uint8Array(await z.arrayBuffer());let s='';for(const x of b)s+=String.fromCharCode(x);location.href='https://pietroppeter.github.io/aoc-nimony/#aoc='+btoa(s).replace(/\+/g,'-').replace(/\//g,'_').replace(/=+$/,'')})()"""

proc puzzleUrl(): string = "https://adventofcode.com/" & $st.year & "/day/" & $st.day

proc pasteBox(): string =
  "<div class=\"aoc-paste\"><button class=\"pbtn\" data-act=\"pasteaoc\">Paste the copied page</button>" &
    "<textarea id=\"aoc-paste\" rows=\"2\" placeholder=\"…or touch and hold here and choose Paste\" " &
    "aria-label=\"Paste the AoC page here\"></textarea>" &
    "<p class=\"hint\">It also takes examples with their answers, one block each after a line " &
    "<code>@@ example 11 31</code> (part 1, part 2; <code>-</code> if not known): they replace the examples in Input.</p></div>"

proc renderPuzzle() =
  show("puzzle", st.puzzleOpen)
  setText("btn-puzzle", if st.puzzleOpen: "Hide" else: "Puzzle")
  if not st.puzzleOpen: return
  let html = hGet(toJs(key("puzzle")))
  var h = "<div class=\"ptop\"><a href=\"" & puzzleUrl() & "\" target=\"_blank\" rel=\"noopener\">Day " & $st.day &
    " on adventofcode.com ↗</a><span id=\"puzzle-msg\"></span></div>"
  if html.len > 0:
    h.add "<div class=\"aoc\">" & html & "</div>" &
      "<p class=\"hint\">Solved part 1? Copy the AoC page again (Select all, Copy) and paste it here to bring in part 2.</p>" &
      pasteBox()
  else:
    h.add "<div class=\"aoc-setup\"><p><b>Bring the puzzle here, readable.</b> Nothing goes anywhere else: it stays in this browser.</p><ol>" &
      "<li><a href=\"" & puzzleUrl() & "\" target=\"_blank\" rel=\"noopener\">Open Day " & $st.day & "</a> on adventofcode.com.</li>" &
      "<li>Touch and hold some text, tap <b>Select all</b>, then <b>Copy</b>.</li>" &
      "<li>Come back and paste it here (part 2 too, once you have solved part 1).</li></ol>" &
      pasteBox() &
      "<p class=\"hint\">Your puzzle input: open <b>get your puzzle input</b> at the bottom of the AoC page, copy it the same way and paste it in <b>Input</b>.</p>" &
      "<details><summary>Or a one-tap bookmark (brings your input too)</summary><ol>" &
      "<li><button class=\"inline\" data-copy=\"" & esc(bookmarklet) & "\">Copy the bookmark code</button></li>" &
      "<li><b>Chrome on Android</b>: bookmark any page (⋮ › ☆), edit that bookmark, name it <i>nimonyaoc</i> and paste the code as its URL. " &
      "On the AoC page, type <i>nimonyaoc</i> in the address bar and tap the bookmark that shows up (Chrome runs it only that way, not from the bookmarks list).</li>" &
      "<li><b>Safari on iPhone</b>: bookmark any page (Share › Add Bookmark), then edit that bookmark and paste the code as its address. " &
      "On the AoC page, open your bookmarks and tap it.</li>" &
      "<li>The bookmark opens the app at pietroppeter.github.io, which keeps its own copy of your work, apart from the claude.ai version.</li></ol>" &
      "<p class=\"hint\">On a computer, drag this to the bookmarks bar: <a class=\"bm\" href=\"" & esc(bookmarklet) & "\">To Nimony AoC</a></p></details></div>"
  setHtml("puzzle-body", h)
  if html.len > 0: decoratePuzzle()

proc setExamples(): int =
  ## the examples of a pasted `@@ example` block replace the ones in Input; returns how many
  let raw = pendingExamples()
  result = 0
  if raw.len == 0: return
  var vals: seq[(string, string, string)] = @[]
  for rec in raw.split('\x1e'):
    let f = rec.split('\x1f')
    if f.len == 3: vals.add (f[0], f[1], f[2])
  if vals.len == 0: return
  for i in vals.len + 1 .. st.examples:
    hSet(exKey("example", i), "")
    hSet(exKey("exp1", i), "")
    hSet(exKey("exp2", i), "")
  st.examples = vals.len
  renderExamples(vals)
  saveAll()
  allStats()
  result = vals.len

proc importPuzzle(year, day: int) =
  if year >= 2015: st.year = year
  st.day = day
  let html = pendingHtml()
  let input = pendingInput()
  hSet(key("puzzle"), html)
  var got = "the puzzle text"
  if input.len > 0 and hGet(toJs(key("input"))).strip.len == 0:
    hSet(key("input"), input)
    got.add " and your puzzle input"
  elif input.len > 0:
    got.add " (your saved puzzle input was kept)"
  st.puzzleOpen = true
  loadDay()
  let n = setExamples()
  if n > 0: got.add " and " & $n & (if n == 1: " example" else: " examples")
  setText("puzzle-msg", "Imported " & got & ".")

proc useExample(k: int) =
  ## the k-th example block of the puzzle text becomes an example (the first empty one, or a new one)
  let text = preText(k)
  if text.len == 0: return
  var vals = exampleValues()
  var slot = -1
  for i in 0 ..< vals.len:
    if vals[i][0].strip.len == 0:
      slot = i
      break
  if slot < 0:
    vals.add (text, "", "")
    slot = vals.len - 1
  else:
    vals[slot][0] = text
  st.examples = vals.len
  renderExamples(vals)
  saveAll()
  allStats()
  setText("puzzle-msg", "Example " & $(slot + 1) & " set: add its expected answers in Input.")

proc parsedAnswers(output: string): seq[(int, string)] =
  ## the `Part N: value` lines of the program's output
  result = @[]
  for line in output.splitLines:
    let l = line.strip
    if l.startsWith("Part ") and ':' in l:
      let colon = l.find(':')
      let n = toInt(l.substr(5, colon - 1).strip, -1)
      if n > 0: result.add (n, l.substr(colon + 1).strip)

proc errorsHtml(text: string): string =
  ## compiler messages, with `main.nim(L, C)` turned into links to the line
  result = ""
  for line in text.splitLines:
    if line.len == 0: continue
    var at = line.find("main.nim(")
    if at >= 0:
      let close = line.find(')', at)
      let inner = line.substr(at + 9, close - 1)
      let comma = inner.find(',')
      let ln = toInt(inner.substr(0, comma - 1).strip)
      let col = toInt(inner.substr(comma + 1).strip)
      let msg = line.substr(close + 1).strip
      let cls = if "Error" in msg: "err" elif "Trace" in msg: "trace" else: "hint"
      result.add "<li class=\"" & cls & "\"><button class=\"loc\" data-act=\"goto " & $ln & " " & $col &
        "\">line " & $ln & "</button> <span>" & esc(msg) & "</span></li>"
    else:
      result.add "<li class=\"raw\">" & esc(line) & "</li>"
  result = "<ul class=\"errors\">" & result & "</ul>"

proc answersHtml(c: Case; verdicts: var (int, int)): string =
  ## the answer cards of one run, each checked against its expected value
  result = ""
  let answers = parsedAnswers(c.output)
  if answers.len == 0: return
  result.add "<div class=\"answers\">"
  for (n, v) in answers:
    let expId = if n == 1: c.exp1 elif n == 2: c.exp2 else: ""
    let expected = if expId.len > 0: getValue(toJs(expId)).strip else: ""
    var verdict = ""
    var cls = "ans"
    if expected.len > 0:
      if expected == v:
        verdict = "<span class=\"tick\">✓ matches</span>"
        cls = "ans good"
        inc verdicts[0]
      else:
        verdict = "<span class=\"cross\">✗ expected " & esc(expected) & "</span>"
        cls = "ans wrong"
        inc verdicts[1]
    result.add "<div class=\"" & cls & "\"><span class=\"part\">Part " & $n & "</span><b>" & esc(v) &
      "</b>" & verdict & "<button class=\"copy\" data-copy=\"" & esc(v) & "\">Copy</button></div>"
  result.add "</div>"

proc renderOutput() =
  var h = ""
  let many = st.cases.len > 1
  let modeName = if st.mode == mInput: "the puzzle input" elif many: $st.cases.len & " examples" else: "the example"
  if not st.compileOk:
    h.add "<p class=\"status bad\">Did not compile <small>" & $st.compileMs & " ms</small></p>"
    h.add errorsHtml(st.compileText)
  elif st.running:
    h.add "<p class=\"status run\">Running on " &
      (if many and st.compileMs > 0: "example " & $(st.cur + 1) & " of " & $st.cases.len else: modeName) & "…</p>"
  elif st.compileMs > 0 and st.cases.len > 0:
    var runMs = 0
    var failed = -1
    for k in 0 ..< st.cases.len:
      runMs += st.cases[k].runMs
      if failed < 0 and st.cases[k].done and st.cases[k].exitCode != 0: failed = k
    let ok = failed < 0
    h.add "<p class=\"status " & (if ok: "ok" else: "bad") & "\">" &
      (if ok: "Ran on " & modeName
       else: (if many: st.cases[failed].name & " stopped" else: "Stopped") & " with exit code " & $st.cases[failed].exitCode) &
      " <small>compile " & $st.compileMs & " ms · run " & $runMs & " ms</small></p>"
  if st.compileOk:
    for k in 0 ..< st.cases.len:
      let c = st.cases[k]
      if not c.done and c.output.len == 0 and c.err.len == 0: continue
      var verdicts = (0, 0)
      let body = answersHtml(c, verdicts)
      if many:
        let mark = if verdicts[1] > 0: " <span class=\"cross\">✗</span>" elif verdicts[0] > 0: " <span class=\"tick\">✓</span>" else: ""
        h.add "<h3 class=\"case\">" & esc(c.name) & mark & "</h3>"
      h.add body
      if c.output.len > 0:
        h.add "<details class=\"out\"" & (if many and body.len > 0: "" else: " open") &
          "><summary>Output</summary><pre class=\"stdout\">" & esc(c.output) & "</pre></details>"
      if c.err.len > 0:
        h.add "<h3 class=\"sub\">Runtime</h3>" & errorsHtml(c.err)
  if h.len == 0:
    h = "<p class=\"empty\">Tap <b>Test</b> to run your code on the examples, <b>Input</b> for your puzzle input.</p>"
  setHtml("output", h)

# ---- the std browser ---------------------------------------------------------------

proc isRoutineKw(w: string): bool =
  w in ["proc", "func", "iterator", "template", "macro", "converter", "method"]

proc outline(src: string): seq[Sym] =
  ## the exported routines, types and constants of a module, with their docs
  result = @[]
  let ls = src.splitLines
  var i = 0
  var section = ""
  while i < ls.len:
    let l = ls[i]
    let w = l.word(0)
    if l.len > 0 and l[0] != ' ':
      section = if w in ["type", "const", "let", "var"] and l.strip == w: w else: ""
    if l.len > 0 and l[0] != ' ' and isRoutineKw(w):
      let nameEnd = block:
        var j = w.len + 1
        while j < l.len and l[j] notin {'*', '(', '[', ' ', ':', '='}: inc j
        j
      let name = l.substr(w.len + 1, nameEnd - 1).strip(chars = {'`'})
      if nameEnd < l.len and l[nameEnd] == '*':
        var sig = l
        var j = i
        while not sig.strip.endsWith("=") and j + 1 < ls.len and ls[j + 1].startsWith("    ") and j - i < 6:
          inc j
          sig.add "\n" & ls[j]
        var doc = ""
        var k = j + 1
        while k < ls.len and ls[k].strip.startsWith("##"):
          doc.add ls[k].strip.substr(2).strip & "\n"
          inc k
        var s = sig.strip
        if s.endsWith("="): s = s.substr(0, s.len - 2).strip
        result.add Sym(kind: w, name: name, sig: s, doc: doc, line: i + 1)
        i = k
        continue
    elif section.len > 0 and l.startsWith("  ") and not l.startsWith("   ") and l.len > 2 and l[2] in {'a'..'z', 'A'..'Z'}:
      let t = l.strip
      var j = 0
      while j < t.len and t[j] in {'a'..'z', 'A'..'Z', '0'..'9', '_'}: inc j
      if j < t.len and t[j] == '*':
        var doc = ""
        var k = i + 1
        while k < ls.len and ls[k].strip.startsWith("##"):
          doc.add ls[k].strip.substr(2).strip & "\n"
          inc k
        result.add Sym(kind: section, name: t.substr(0, j - 1), sig: t, doc: doc, line: i + 1)
    inc i

proc moduleDoc(src: string): string =
  result = ""
  for l in src.splitLines:
    let t = l.strip
    if t.startsWith("##"): result.add t.substr(2).strip & "\n"
    elif t.len == 0 or t.startsWith("#"):
      if result.len > 0 and t.len == 0: break
    else: break

proc shortName(path: string): string =
  result = path
  let at = path.find("/lib/")
  if at >= 0: result = path.substr(at + 5)
  if result.endsWith(".nim"): result = result.substr(0, result.len - 5)

proc inlineMd(s: string): string =
  ## `code` and **bold** in a doc comment
  result = ""
  var i = 0
  let e = esc(s)
  while i < e.len:
    if e[i] == '`':
      var j = i + 1
      while j < e.len and e[j] != '`': inc j
      result.add "<code>" & e.substr(i + 1, j - 1) & "</code>"
      i = j + 1
    elif i + 1 < e.len and e[i] == '*' and e[i + 1] == '*':
      var j = i + 2
      while j + 1 < e.len and not (e[j] == '*' and e[j + 1] == '*'): inc j
      result.add "<b>" & e.substr(i + 2, j - 1) & "</b>"
      i = j + 2
    else:
      result.add e[i]
      inc i

proc docHtml(doc: string): string =
  result = ""
  var inCode = false
  var para = ""
  for l in doc.splitLines:
    if l.startsWith("```"):
      if inCode: result.add "</code></pre>"
      else:
        if para.len > 0: result.add "<p>" & inlineMd(para) & "</p>"
        para = ""
        result.add "<pre class=\"mini\"><code>"
      inCode = not inCode
    elif inCode: result.add esc(l) & "\n"
    elif l.len == 0:
      if para.len > 0: result.add "<p>" & inlineMd(para) & "</p>"
      para = ""
    else: para.add l & " "
  if para.len > 0: result.add "<p>" & inlineMd(para) & "</p>"

proc kindRank(k: string): int =
  case k
  of "type": 0
  of "const", "let", "var": 1
  of "proc", "func": 2
  of "iterator": 3
  of "template", "macro": 4
  else: 5

proc renderStdHome() =
  var h = "<div class=\"std-intro\"><p>Nimony's standard library, as it is in this build. " &
    "<b>Ready</b> modules are precompiled into the app: import them with <code>import std/[…]</code>.</p></div>"
  var ready, other = ""
  for line in stdList().splitLines:
    if line.len == 0: continue
    let parts = line.split('\t')
    let path = parts[0]
    let isReady = parts.len > 1 and parts[1] == "1"
    let item = "<li><button data-act=\"std " & esc(path) & "\">" & esc(shortName(path)) & "</button></li>"
    if isReady: ready.add item
    else: other.add item
  h.add "<h3 class=\"sub\">Ready to import</h3><ul class=\"mods ready\">" & ready & "</ul>"
  h.add "<h3 class=\"sub\">Browse only</h3><ul class=\"mods\">" & other & "</ul>"
  h.add "<h3 class=\"sub\">Guides</h3><ul class=\"mods guides\">" &
    "<li><button data-act=\"guide aoc\">Nimony for AoC</button></li>" &
    "<li><button data-act=\"guide /nimony/doc/language.md\">Language manual</button></li>" &
    "<li><button data-act=\"guide /nimony/doc/stdlib.md\">Stdlib guide</button></li>" &
    "<li><button data-act=\"guide /nimony/doc/differences.md\">Differences from Nim 2</button></li>" &
    "<li><button data-act=\"guide /nimony/doc/porting.md\">Porting from Nim 2</button></li></ul>"
  setHtml("std-body", h)
  setText("std-title", "Standard library")

proc renderModule(path: string; focusLine = 0) =
  st.stdPath = path
  let src = stdSrc(toJs(path))
  var syms = outline(src)
  # types first, then constants, procs, iterators, templates
  for i in 1 ..< syms.len:
    var j = i
    while j > 0 and kindRank(syms[j - 1].kind) > kindRank(syms[j].kind):
      swap(syms[j - 1], syms[j])
      dec j
  var h = "<p class=\"crumbs\"><button data-act=\"stdhome\">‹ All modules</button> <button data-act=\"src " &
    esc(path) & " 1\">Source</button></p>"
  let md = moduleDoc(src)
  if md.len > 0: h.add "<div class=\"moddoc\">" & docHtml(md) & "</div>"
  var lastKind = ""
  for s in syms:
    let group = case s.kind
      of "proc", "func": "Procs"
      of "iterator": "Iterators"
      of "template", "macro": "Templates"
      of "type": "Types"
      of "const", "let", "var": "Constants and variables"
      else: "Other"
    if group != lastKind:
      h.add "<h3 class=\"sub\">" & group & "</h3>"
      lastKind = group
    let open = if focusLine == s.line: " open id=\"focus\"" else: ""
    h.add "<details class=\"sym\"" & open & "><summary><span class=\"kind\">" & esc(s.kind) &
      "</span> " & esc(s.name) & "</summary><pre class=\"sig\"><code>" & highlight(s.sig) &
      "</code></pre>" & docHtml(s.doc) & "<button class=\"srcbtn\" data-act=\"src " & esc(path) & " " &
      $s.line & "\">Source, line " & $s.line & "</button></details>"
  if syms.len == 0: h.add "<p class=\"empty\">No exported symbols found.</p>"
  setHtml("std-body", h)
  setText("std-title", shortName(path))
  if focusLine > 0: scrollToId("focus")

proc renderSource(path: string; line: int) =
  let src = stdSrc(toJs(path))
  var h = "<p class=\"crumbs\"><button data-act=\"std " & esc(path) & "\">‹ " & esc(shortName(path)) & "</button></p>"
  h.add "<pre class=\"source\"><code>"
  var n = 1
  for l in src.splitLines:
    let cls = if n == line: "ln at" else: "ln"
    let idAttr = if n == line: " id=\"srcline\"" else: ""
    h.add "<span class=\"" & cls & "\"" & idAttr & "><i>" & $n & "</i>" & highlight(l).strip(leading = false, chars = {'\n'}) & "</span>\n"
    inc n
  h.add "</code></pre>"
  setHtml("std-body", h)
  setText("std-title", shortName(path) & ".nim")
  scrollToId("srcline")

proc buildIndex() =
  if st.stdIndex.len > 0: return
  for line in stdList().splitLines:
    if line.len == 0: continue
    let path = line.split('\t')[0]
    for s in outline(stdSrc(toJs(path))):
      st.stdIndex.add (path, s)

proc renderSearch(q: string) =
  let query = q.strip.toLowerAscii
  if query.len == 0:
    renderStdHome()
    return
  buildIndex()
  var exact, prefix, contains = ""
  var count = 0
  for (path, s) in st.stdIndex:
    let n = s.name.toLowerAscii
    if query in n:
      var sig = s.sig.splitLines[0]
      let open = sig.find('(')
      sig = if open >= 0: sig.substr(open) else: ""
      if sig.len > 90: sig = sig.substr(0, 89) & "…"
      let item = "<li><button data-act=\"sym " & esc(path) & " " & $s.line & "\"><b>" & esc(s.name) &
        "</b> <span class=\"kind\">" & esc(s.kind) & "</span> <small>" & esc(shortName(path)) &
        "</small><code class=\"rsig\">" & esc(sig) & "</code></button></li>"
      if n == query: exact.add item
      elif n.startsWith(query): prefix.add item
      elif count < 150: contains.add item
      inc count
  let all = exact & prefix & contains
  setHtml("std-body", if all.len == 0: "<p class=\"empty\">Nothing exported matches “" & esc(q) & "”.</p>"
                      else: "<ul class=\"results\">" & all & "</ul>")
  setText("std-title", $count & " matches")

# ---- guides ----------------------------------------------------------------------------

const aocGuide = """# Nimony for Advent of Code

## Running
Tap **Test** to run on the examples you pasted in **Input**, **Input** to run on your puzzle input. Your program reads the chosen text as `input.txt`. Put each example's answers in its expected boxes and the output view checks them for you. When a puzzle gives several examples, **+ Add another example**: Test compiles once and runs every example in turn.

## The aoc module
`import std/aoc` gives `input()`, `lines()`, `blocks()` (split on blank lines), `grid()`, `ints(s)` and `ints64(s)` (every integer in a string), `isTest()` (true on Test, false on Input: for an example that needs other constants), `answer(part, value)` and `run(solve)`, which reports an error instead of dying silently.

## Things that differ from Nim 2
- `int` is 32 bits on this wasm target. Use `int64` (`0'i64`, `ints64`) when an answer can pass 2 147 483 647.
- A proc that can fail (`parseInt`, `t[key]`, index checks) is `{.raises.}`, and its caller must be `{.raises.}` too or use `try`/`except`. Wrap your top level in `run solve`.
- Errors are `ErrorCode` values: `except ErrorCode as e: echo e`.
- No `strformat`, `sugar` or `strscans` yet: build strings with `&` and `$`.
- `result` must be initialised before `result.add`: write `result = @[]` or `result = ""` first.
- Generics need explicit instantiation more often: `initTable[string, int]()`.
- A template that calls one of its `untyped` parameters, like `picker(t)`, needs `{.feature: "untyped".}` at the top of the file; without it you get "attempt to call routine".
- `echo` and `debugEcho` cannot print a tuple yet: print its fields, `echo kv.key, " ", kv.val`.

## The puzzle
**Puzzle** (before Test) opens the day's text under the header, restyled to read on a phone. On the adventofcode.com page tap **Select all** and **Copy**, then paste it in the panel; or set up the bookmark the panel describes, which also brings your puzzle input (if empty here). The paste box also takes examples with their answers, after the puzzle text or on their own, one block each:

```
@@ example 11 31
3   4
4   3
```

The numbers after `example` are the expected answers for part 1 and part 2 (`-` or nothing when not known yet). Examples pasted this way replace the ones in **Input**. A first line `@@ day 2026 3` says which day it is for. The same text also travels as a link, `#p=` followed by the text deflated and base64url-encoded (`tools/puzzleurl.nim` in the repo makes one): opening it loads the puzzle text and examples. Each code block of the puzzle text also has **Use as example**.

## Sharing
**Share** under the editor makes a link with your code and your name (set once, kept in this browser). Whoever opens it sees the code read only and can run it on their own input. **Fork to edit** copies it into their own day. Tapping a line number leaves a note or a question; **Send notes** makes a new link with the code and every note, to send back, or copies the discussion as Markdown.

## Keys
The bar above the keyboard types the symbols phones hide. **⇥** indents, **⇤** outdents, Return keeps the indentation. Everything is saved in this browser as you type, per day.
"""

proc slug(s: string): string =
  result = ""
  for c in s.toLowerAscii:
    if c in {'a'..'z', '0'..'9'}: result.add c
    elif result.len > 0 and result[result.len - 1] != '-': result.add '-'

proc mdToHtml(md: string; toc: var string): string =
  ## enough Markdown for the Nimony docs: headings, fences, lists, paragraphs
  result = ""
  toc = ""
  var inCode = false
  var para = ""
  var inList = false
  proc flush(result: var string; para: var string; inList: var bool) =
    if para.len > 0:
      result.add "<p>" & inlineMd(para) & "</p>"
      para = ""
    if inList:
      result.add "</ul>"
      inList = false
  for l in md.splitLines:
    if l.startsWith("```"):
      if inCode: result.add "</code></pre>"
      else:
        flush(result, para, inList)
        result.add "<pre class=\"mini\"><code>"
      inCode = not inCode
    elif inCode: result.add highlight(l).strip(leading = false, chars = {'\n'}) & "\n"
    elif l.startsWith("#"):
      flush(result, para, inList)
      var level = 0
      while level < l.len and l[level] == '#': inc level
      let title = l.substr(level).strip
      let id = "g-" & slug(title)
      if level <= 3:
        let h = if level == 1: "h2" elif level == 2: "h3" else: "h4"
        result.add "<" & h & " id=\"" & id & "\"><a class=\"back\" href=\"#guide-toc\" data-act=\"toc\">" &
          inlineMd(title) & "</a></" & h & ">"
        if level == 2: toc.add "<li><a href=\"#" & id & "\" data-act=\"jump " & id & "\">" & inlineMd(title) & "</a></li>"
    elif l.strip.startsWith("- ") or l.strip.startsWith("* "):
      if para.len > 0:
        result.add "<p>" & inlineMd(para) & "</p>"
        para = ""
      if not inList:
        result.add "<ul>"
        inList = true
      result.add "<li>" & inlineMd(l.strip.substr(2)) & "</li>"
    elif l.strip.len == 0: flush(result, para, inList)
    else:
      if inList and l.startsWith("  "):
        result.add "<p class=\"cont\">" & inlineMd(l.strip) & "</p>"
      else:
        if inList:
          result.add "</ul>"
          inList = false
        para.add l.strip & " "
  flush(result, para, inList)
  if inCode: result.add "</code></pre>"

proc renderGuide(which: string) =
  let md = if which == "aoc": aocGuide else: stdSrc(toJs(which))
  var toc = ""
  let body = mdToHtml(md, toc)
  var h = "<p class=\"crumbs\"><button data-act=\"stdhome\">‹ All modules</button></p>"
  if toc.len > 0: h.add "<nav class=\"toc\" id=\"guide-toc\"><b>Contents</b><ol>" & toc & "</ol></nav>"
  h.add "<article class=\"guide\">" & body & "</article>"
  setHtml("std-body", h)
  setText("std-title", if which == "aoc": "Nimony for AoC" else: shortName(which.replace("/nimony/doc/", "")))


# ---- sharing: links, read-only view, fork, notes ------------------------------------------
# A link carries a small text payload, deflated and base64url'd by the host into `#s=...`:
#   aoc-nimony 1 / by NAME / day YEAR DAY / note LINE NAME TEXT (\n escaped) ... / code / the code

proc myId(): string = hGet("aoc-nimony/me").strip

proc escNote(s: string): string = s.replace("\\", "\\\\").replace("\n", "\\n")

proc unescNote(s: string): string =
  result = ""
  var i = 0
  while i < s.len:
    if s[i] == '\\' and i + 1 < s.len:
      result.add(if s[i + 1] == 'n': '\n' else: s[i + 1])
      i += 2
    else:
      result.add s[i]
      inc i

proc payload(sh: Shared): string =
  result = "aoc-nimony 1\nby " & sh.by & "\nday " & $sh.year & " " & $sh.day & "\n"
  for n in sh.notes:
    result.add "note " & $n.line & " " & n.by & " " & escNote(n.text) & "\n"
  result.add "code\n" & sh.code

proc parseShared(text: string; ok: var bool): Shared =
  result = Shared(by: "", year: 0, day: 0, code: "", notes: @[])
  ok = false
  let ls = text.split('\n')
  if ls.len < 2 or not ls[0].startsWith("aoc-nimony "): return
  var i = 1
  while i < ls.len:
    let l = ls[i]
    inc i
    if l == "code":
      var code = ""
      for k in i ..< ls.len:
        if k > i: code.add '\n'
        code.add ls[k]
      result.code = code
      ok = result.year > 0 and result.day > 0
      return
    case l.word(0)
    of "by": result.by = l.after("by ").strip
    of "day":
      result.year = toInt(l.word(1))
      result.day = toInt(l.word(2))
    of "note":
      result.notes.add Note(line: toInt(l.word(1)), by: l.word(2), text: unescNote(l.restAfterWords(3)))
    else: discard

proc nameOk(s: string): bool =
  result = s.len > 0 and s.len <= 40
  for c in s:
    if c notin {'a'..'z', 'A'..'Z', '0'..'9', '_', '-', '.'}: return false

proc codeHash(s: string): string =
  var h = 5381
  for c in s: h = (h * 33 + ord(c)) and 0x3fffffff
  result = $h

proc viewKey(): string =
  "aoc-nimony/notes/" & st.view.by & "/" & $st.view.year & "/" & $st.view.day & "/" & codeHash(st.view.code)

proc saveLocalNotes() =
  ## the notes added here, kept per shared code until they are sent back
  var s = ""
  for k in st.linkNotes ..< st.view.notes.len:
    let n = st.view.notes[k]
    s.add "note " & $n.line & " " & n.by & " " & escNote(n.text) & "\n"
  hSet(viewKey(), s)

proc loadLocalNotes() =
  for l in hGet(toJs(viewKey())).split('\n'):
    if l.startsWith("note "):
      st.view.notes.add Note(line: toInt(l.word(1)), by: l.word(2), text: unescNote(l.restAfterWords(3)))

proc nameField(): string =
  "<label class=\"name\">Your name <input id=\"my-id\" value=\"" & esc(myId()) &
    "\" placeholder=\"e.g. pietroppeter\" autocomplete=\"nickname\" autocapitalize=\"off\" spellcheck=\"false\"></label>"

proc takeName(): bool =
  ## saves the name typed in the sheet or composer; false if it is not usable
  let n = getValue("my-id").strip
  if n.len > 0 and nameOk(n): hSet("aoc-nimony/me", n)
  result = nameOk(myId())

proc sheet(html: string) =
  setHtml("sheet-body", html)
  show("sheet", html.len > 0)

proc notesMarkdown(): string =
  let v = st.view
  result = "## Day " & $v.day & " (" & $v.year & ") by " & v.by & "\n\n```nim\n" & v.code
  if not v.code.endsWith("\n"): result.add "\n"
  result.add "```\n"
  if v.notes.len > 0:
    result.add "\n### Notes\n\n"
    let ls = v.code.splitLines
    for n in v.notes:
      let src = if n.line >= 1 and n.line <= ls.len: ls[n.line - 1].strip else: ""
      result.add "- **line " & $n.line & "** `" & src & "`, " & n.by & ": " & n.text.replace("\n", " ") & "\n"

proc renderView() =
  let v = st.view
  let mine = v.by == myId()
  var h = "<div class=\"shared-head\"><div><b>" & esc(v.by) & "</b>" &
    (if mine: " (you)" else: "") & " · Day " & $v.day & " " & $v.year &
    "<small>Read only. Tap a line number to leave a note or a question.</small></div>" &
    "<div class=\"shared-acts\"><button class=\"primary\" data-act=\"fork\">Fork to edit</button>" &
    "<button data-act=\"discuss\">Send notes" & (if v.notes.len > 0: " (" & $v.notes.len & ")" else: "") & "</button>" &
    "<button data-act=\"closeview\">Close</button></div></div>"
  h.add "<pre class=\"ro\"><code>"
  var n = 1
  let me = myId()
  for l in v.code.splitLines:
    let has = block:
      var c = false
      for x in v.notes:
        if x.line == n: c = true
      c
    h.add "<div class=\"ln" & (if has: " noted" else: "") & "\"><button class=\"lnum\" data-act=\"note " & $n &
      "\" aria-label=\"Note on line " & $n & "\">" & $n & "</button><span>" &
      highlight(l).strip(leading = false, chars = {'\n'}) & "</span></div>"
    var k = 0
    for x in v.notes:
      if x.line == n:
        let del = if k >= st.linkNotes and x.by == me: "<button class=\"del\" data-act=\"delnote " & $k &
          "\" aria-label=\"Delete note\">×</button>" else: ""
        h.add "<div class=\"note\"><b>" & esc(x.by) & "</b> " & esc(x.text) & del & "</div>"
      inc k
    if st.noteLine == n:
      h.add "<div class=\"composer\">" & (if nameOk(me): "" else: nameField()) &
        "<p id=\"note-msg\" class=\"bad\"></p><textarea id=\"note-text\" rows=\"3\" placeholder=\"A note or a question on line " & $n & "\"></textarea>" &
        "<div><button class=\"primary\" data-act=\"addnote " & $n & "\">Add note</button> " &
        "<button data-act=\"note 0\">Cancel</button></div></div>"
    inc n
  h.add "</code></pre>"
  setHtml("view", h)

proc enterView(sh: Shared; fromLink: int) =
  st.view = sh
  st.linkNotes = fromLink
  st.viewing = true
  st.noteLine = 0
  loadLocalNotes()
  st.year = sh.year
  st.day = sh.day
  loadDay()
  show("view", true)
  show("editor-area", false)
  renderView()
  showTab("code")

proc leaveView() =
  st.viewing = false
  st.noteLine = 0
  show("view", false)
  show("editor-area", true)
  setHtml("view", "")
  clearHash()

proc shareSheet() =
  sheet("<h2>Share Day " & $st.day & "</h2><p class=\"hint\">The link holds your code, compressed. Whoever opens it " &
    "sees it read only with your name, can run it on their own input, fork it, and leave notes on lines. " &
    "Your inputs and answers stay here.</p>" & nameField() &
    "<p id=\"sheet-msg\" class=\"bad\"></p><div class=\"sheet-acts\"><button class=\"primary\" data-act=\"sharelink\">Create link</button>" &
    "<button data-act=\"closesheet\">Cancel</button></div>")

proc linkSheet(url: string) =
  var h = ""
  if st.viewing:
    h = "<h2>Send your notes back</h2><p class=\"hint\">This link carries " & esc(st.view.by) &
      "'s code with " & (if st.view.notes.len == 1: "its note" else: "all " & $st.view.notes.len & " notes") & ". Send it to them, or to anyone: they can add to the discussion and send it on.</p>"
  else:
    h = "<h2>Link ready</h2><p class=\"hint\">Day " & $st.day & " by " & esc(myId()) & ", " & $url.len & " characters.</p>"
  h.add "<input class=\"url\" readonly value=\"" & esc(url) & "\" aria-label=\"Link\">" &
    "<div class=\"sheet-acts\"><button class=\"primary\" data-share-url=\"" & esc(url) & "\">Share…</button>" &
    "<button data-copy=\"" & esc(url) & "\">Copy link</button>"
  if st.viewing: h.add "<button data-copy=\"" & esc(notesMarkdown()) & "\">Copy as Markdown</button>"
  h.add "<button data-act=\"closesheet\">Done</button></div>"
  sheet(h)

proc fork() =
  let prev = hGet(toJs(key("code")))
  let v = st.view
  if prev.len > 0 and prev != v.code: hSet(key("code-before-fork"), prev)
  hSet(key("code"), v.code)
  hSet(key("forked-from"), v.by)
  leaveView()
  loadDay()
  sheet("<h2>Forked</h2><p class=\"hint\">" & esc(v.by) & "'s code is now your Day " & $v.day &
    " code: edit and run it as yours." & (if prev.len > 0 and prev != v.code:
      " Your previous code is kept: <button class=\"inline\" data-act=\"unfork\">Restore it</button>" else: "") &
    "</p><div class=\"sheet-acts\"><button class=\"primary\" data-act=\"closesheet\">Edit</button></div>")

# ---- running ------------------------------------------------------------------------------

proc resetRun() =
  st.cases = @[]
  st.cur = 0
  st.compileMs = 0
  st.compileOk = true
  st.compileText = ""

proc startRun(mode: Mode) =
  if not st.loaded or st.running: return
  saveAll()
  resetRun()
  st.mode = mode
  if mode == mInput:
    if getValue("in-input").len > 0:
      st.cases.add Case(name: "Puzzle input", input: "in-input", exp1: "ans1", exp2: "ans2", output: "", err: "")
  else:
    for i in 1 .. st.examples:
      if getValue(toJs(exId("in-example", i))).len > 0:
        st.cases.add Case(name: "Example " & $i, input: exId("in-example", i), exp1: exId("exp1", i),
                          exp2: exId("exp2", i), output: "", err: "")
  if st.cases.len == 0:
    setHtml("output", "<p class=\"status bad\">No " & (if mode == mTest: "example" else: "puzzle input") &
      " yet.</p><p class=\"empty\">Paste it in the <button class=\"inline\" data-act=\"tab input\">Input</button> tab first.</p>")
    showTab("out")
    return
  st.running = true
  renderOutput()
  showTab("out")
  var ids = ""
  for c in st.cases:
    if ids.len > 0: ids.add ' '
    ids.add c.input
  let src = if st.viewing: st.view.code else: getValue("editor")
  runRaw(toJs(src), toJs(ids), if mode == mTest: cstring"test" else: cstring"input")

# ---- the token strip (UI branch "strip"): whole tokens the code makes likely ----------------
# Called on every pause in typing with the caret position; renders buttons into #strip.
# Each button carries the text to insert (data-tok), how many chars before the caret it
# replaces (data-del), and where the caret goes after it (data-back: chars back from the end).

const identChars = {'a'..'z', 'A'..'Z', '0'..'9', '_'}
const stmtStarters = ["let", "var", "for", "if", "while", "result", "echo", "return", "elif", "else", "proc", "func", "case", "of"]
const afterDot = ["len", "add", "split", "splitLines", "strip", "parseInt", "contains", "find",
  "high", "low", "startsWith", "endsWith", "replace", "inc", "dec", "toLowerAscii", "items", "pairs"]

proc normName(w: string): string =
  ## Nim's identifier equality, roughly: first char exact, then no case, no underscores
  result = ""
  for i, c in w:
    if i == 0: result.add c
    elif c != '_': result.add toLowerAscii(c)

proc fileIdents(src: string; skipAt: int): seq[(string, int)] =
  ## identifiers of the code with how often they appear (most first); skips the word
  ## that touches position `skipAt` (the one being typed) and the keywords
  result = @[]
  var i = 0
  while i < src.len:
    let c = src[i]
    let atLineStart = i == 0 or src[i - 1] == '\n'
    if atLineStart and (src.continuesWith("import ", i) or src.continuesWith("from ", i) or src.continuesWith("include ", i)):
      while i < src.len and src[i] != '\n': inc i     # module names are not values
    elif c == '{' and i + 1 < src.len and src[i + 1] == '.':
      while i + 1 < src.len and not (src[i] == '.' and src[i + 1] == '}'): inc i   # pragmas
      i += 2
    elif c == '#':
      while i < src.len and src[i] != '\n': inc i
    elif c == '"':
      inc i
      while i < src.len and src[i] != '"' and src[i] != '\n':
        if src[i] == '\\': inc i
        inc i
      inc i
    elif c in {'a'..'z', 'A'..'Z', '_'}:
      var j = i
      while j < src.len and src[j] in identChars: inc j
      let w = src.substr(i, j - 1)
      if not (skipAt >= i and skipAt <= j) and not isKeyword(w) and w.len > 1:
        var found = false
        for k in 0 ..< result.len:
          if result[k][0] == w:
            result[k][1] = result[k][1] + 1
            found = true
            break
        if not found: result.add (w, 1)
      i = j
    elif c in {'0'..'9'}:
      while i < src.len and src[i] in identChars: inc i
    else: inc i
  # most used first (a small insertion sort: files are short)
  for a in 1 ..< result.len:
    var b = a
    while b > 0 and result[b - 1][1] < result[b][1]:
      let t = result[b - 1]
      result[b - 1] = result[b]
      result[b] = t
      dec b

proc importedModules(src: string): seq[string] =
  ## the module names of the `import` lines (`import std/[strutils, aoc]` -> strutils, aoc), plus system
  result = @["system"]
  for l in src.splitLines:
    let t = l.strip
    if t.startsWith("import ") or t.startsWith("from "):
      var cur = ""
      for c in t.substr(t.find(' ') + 1) & ",":
        if c in identChars: cur.add c
        elif c == '/': cur = ""
        elif c in {',', ']', ' '}:
          if cur.len > 0 and cur != "std" and cur != "import": result.add cur
          cur = ""
        if c == ' ' and t.startsWith("from"): break

proc modName(path: string): string =
  let slash = path.rfind('/')
  result = path.substr(slash + 1)
  if result.endsWith(".nim"): result = result.substr(0, result.len - 5)

proc stdNames(src: string): seq[(string, Sym)] =
  ## the exported routines of the modules the code imports (module name, symbol)
  result = @[]
  buildIndex()
  let mods = importedModules(src)
  for (path, s) in st.stdIndex:
    let m = modName(path)
    if m in mods and isRoutineKw(s.kind): result.add (m, s)

proc wantsParens(s: Sym; dotted: bool): bool =
  ## insert `name()` for a call that takes arguments (after a dot: more than the first)
  let open = s.sig.find('(')
  if open < 0 or s.kind == "iterator" and dotted: return false
  let close = s.sig.find(')', open)
  let params = if close > open: s.sig.substr(open + 1, close - 1).strip else: ""
  if params.len == 0: return false
  result = if dotted: ',' in params or ';' in params else: true

proc tokButton(label, tok: string; del: int; back = 0; cls = ""): string =
  result = "<button data-tok=\"" & esc(tok) & "\" data-del=\"" & $del & "\" data-back=\"" & $back & "\"" &
    (if cls.len > 0: " class=\"" & cls & "\"" else: "") & ">" & esc(label) & "</button>"

proc push(items: var seq[string]; seen: var seq[string]; key, html: string) =
  if key notin seen and items.len < 14:
    seen.add key
    items.add html

proc matches(w, prefix: string): bool =
  ## `w` completes `prefix` (Nim style equality), and is not just `prefix` itself
  result = prefix.len == 0 or (normName(w).startsWith(normName(prefix)) and w != prefix)

proc suggest(pos: int) =
  let src = getValue("editor")
  let p = max(0, min(pos, src.len))
  var a = p
  while a > 0 and src[a - 1] in identChars: dec a
  let prefix = src.substr(a, p - 1)
  var ls = a
  while ls > 0 and src[ls - 1] != '\n': dec ls
  let before = src.substr(ls, a - 1)
  let bt = before.strip
  let dotted = before.endsWith(".")
  let words = bt.split(' ')
  var items: seq[string] = @[]
  var seen: seq[string] = @[]
  if prefix.len == 0 and not dotted:
    # what usually comes next, from the shape of the line so far
    if bt.len == 0:
      for k in stmtStarters: push(items, seen, k, tokButton(k, k & (if k == "else": ":" else: " "), 0, 0, "kw"))
    elif words.len == 2 and words[0] == "for" or words.len == 3 and words[0] == "for" and words[1].endsWith(","):
      push(items, seen, "in", tokButton("in", "in ", 0, 0, "kw"))
    elif bt.endsWith(" in") or bt == "in":
      push(items, seen, "0 ..< ", tokButton("0 ..< n", "0 ..< ", 0))
      push(items, seen, "lines()", tokButton("lines()", "lines()", 0))
    elif (bt.startsWith("if ") or bt.startsWith("elif ") or bt.startsWith("while ")) and not bt.endsWith(":"):
      for k in ["and", "or", "not", "==", "!=", "<", ">", "in"]: push(items, seen, k, tokButton(k, k & " ", 0, 0, "kw"))
      push(items, seen, ":", tokButton(":", ":", 0, 0, "kw"))
    elif (bt.startsWith("proc ") or bt.startsWith("func ")) and bt.endsWith(")"):
      push(items, seen, ": int =", tokButton(": int =", ": int =", 0, 0, "kw"))
      push(items, seen, " =", tokButton("=", " =", 0, 0, "kw"))
      push(items, seen, " {.raises.} =", tokButton("{.raises.} =", " {.raises.} =", 0, 0, "kw"))
    elif before.endsWith(" ") and bt.len > 0 and bt[^1] in identChars:
      for k in ["=", "+=", "==", "and", "or", "in", ".."]: push(items, seen, k, tokButton(k, k & " ", 0, 0, "kw"))
  # names: the file's own first, then (after a dot or with a prefix) the imported std routines
  if not dotted:
    for (w, n) in fileIdents(src, p):
      if matches(w, prefix): push(items, seen, w, tokButton(w, w, prefix.len))
    if prefix.len > 0:
      for k in keywords:
        if matches(k, prefix): push(items, seen, k, tokButton(k, k & " ", prefix.len, 0, "kw"))
  if dotted or prefix.len > 0:
    let names = stdNames(src)
    if dotted:
      for w in afterDot:
        if not matches(w, prefix): continue
        for (m, s) in names:
          if s.name == w:
            let par = wantsParens(s, true)
            push(items, seen, w, tokButton(w, w & (if par: "()" else: ""), prefix.len, (if par: 1 else: 0)))
            break
    for (m, s) in names:
      if matches(s.name, prefix):
        let par = wantsParens(s, dotted)
        push(items, seen, s.name, tokButton(s.name, s.name & (if par: "()" else: ""), prefix.len, (if par: 1 else: 0), "std"))
    if dotted:
      for (w, n) in fileIdents(src, p):
        if matches(w, prefix): push(items, seen, w, tokButton(w, w, prefix.len))
  var h = ""
  for it in items: h.add it
  setHtml("strip", h)

# ---- the one entry point: H.arg holds the event ----------------------------------------------

proc act() {.exportc: "act".} =
  let a = hArg()
  let verb = a.word(0)
  case verb
  of "boot":
    let last = hGet("aoc-nimony/last")
    st.year = nowYear()
    st.day = nowDay()
    if last.len > 0:
      st.year = toInt(last.word(0), st.year)
      st.day = toInt(last.word(1), st.day)
    loadDay()
    renderOutput()
    renderStdHome()
    allStats()
  of "day":
    if st.viewing: leaveView()
    saveAll()
    let d = toInt(a.word(1))
    st.day = max(1, min(25, st.day + d))
    loadDay()
    resetRun()
    renderOutput()
    allStats()
  of "year":
    if st.viewing: leaveView()
    saveAll()
    st.year = max(2015, min(2030, st.year + toInt(a.word(1))))
    loadDay()
  of "hl": renderHighlight()
  of "suggest": suggest(toInt(a.word(1)))
  of "save":
    saveAll()
    allStats()
  of "test": startRun(mTest)
  of "input": startRun(mInput)
  of "loading": setText("load-state", a.restAfterWords(1))
  of "ready":
    st.loaded = true
    setText("load-state", "Nimony ready · " & a.word(1) & " ms")
  of "compiled":
    st.compileMs = toInt(a.word(1))
    st.compileOk = true
  of "compileError":
    st.compileMs = toInt(a.word(1))
    st.compileOk = false
    st.running = false
    st.compileText = a.restAfterWords(3)
    renderOutput()
  of "case":
    st.cur = max(0, min(st.cases.len - 1, toInt(a.word(1))))
    renderOutput()
  of "out":
    if st.cur < st.cases.len: st.cases[st.cur].output.add a.restAfterWords(1)
    renderOutput()
  of "done":
    if st.cur < st.cases.len:
      st.cases[st.cur].done = true
      st.cases[st.cur].exitCode = toInt(a.word(1))
      st.cases[st.cur].runMs = toInt(a.word(2))
      st.cases[st.cur].err = a.restAfterWords(3)
    renderOutput()
  of "finished":
    st.running = false
    renderOutput()
  of "stopped":
    st.running = false
    if st.cur < st.cases.len:
      st.cases[st.cur].done = true
      st.cases[st.cur].exitCode = -1
      st.cases[st.cur].err = "Stopped."
    renderOutput()
  of "puzzle":
    st.puzzleOpen = not st.puzzleOpen
    renderPuzzle()
  of "aoc":
    if st.viewing: leaveView()
    saveAll()
    importPuzzle(toInt(a.word(1), st.year), max(1, min(25, toInt(a.word(2), st.day))))
    allStats()
  of "useexample": useExample(toInt(a.word(1)))
  of "dayexamples":
    # a puzzle link with only examples: go to its day, then set them
    if st.viewing: leaveView()
    saveAll()
    let y = toInt(a.word(1), st.year)
    if y >= 2015: st.year = y
    st.day = max(1, min(25, toInt(a.word(2), st.day)))
    loadDay()
    discard setExamples()
    showTab("input")
  of "setexamples":
    if st.viewing: leaveView()
    let n = setExamples()
    setText("puzzle-msg", "Set " & $n & (if n == 1: " example" else: " examples") & ": see Input.")
  of "addexample":
    var vals = exampleValues()
    vals.add ("", "", "")
    st.examples = vals.len
    renderExamples(vals)
    saveAll()
    allStats()
  of "delexample":
    let i = toInt(a.word(1))
    var vals = exampleValues()
    if i >= 1 and i <= vals.len and vals.len > 1:
      vals.delete i - 1
      # the last slot is now unused: clear it so it does not come back
      hSet(exKey("example", vals.len + 1), "")
      hSet(exKey("exp1", vals.len + 1), "")
      hSet(exKey("exp2", vals.len + 1), "")
      st.examples = vals.len
      renderExamples(vals)
      saveAll()
      allStats()
  of "goto":
    showTab("code")
    gotoLine(toInt(a.word(1)), toInt(a.word(2)))
  of "tab":
    st.tab = a.word(1)
    showTab(st.tab)
  of "stdhome": renderStdHome()
  of "std": renderModule(a.restAfterWords(1))
  of "sym": renderModule(a.word(1), toInt(a.word(2)))
  of "src": renderSource(a.word(1), toInt(a.word(2)))
  of "search": renderSearch(a.restAfterWords(1))
  of "guide": renderGuide(a.restAfterWords(1))
  of "jump": scrollToId(toJs(a.word(1)))
  of "toc": scrollToId("guide-toc")
  of "view":
    var ok = false
    let sh = parseShared(a.restAfterWords(1), ok)
    if ok: enterView(sh, sh.notes.len)
    else: sheet("<h2>This link is broken</h2><p class=\"hint\">It may have been cut when copied.</p>" &
      "<div class=\"sheet-acts\"><button data-act=\"closesheet\">Close</button></div>")
  of "badlink":
    sheet("<h2>This link is broken</h2><p class=\"hint\">" & esc(a.restAfterWords(1)) & "</p>" &
      "<div class=\"sheet-acts\"><button data-act=\"closesheet\">Close</button></div>")
  of "closeview": leaveView()
  of "sharesheet":
    saveAll()
    shareSheet()
  of "sharelink":
    if not takeName():
      setText("sheet-msg", "Pick a name: letters, digits, - _ or . (up to 40).")
    else:
      saveAll()
      shareRaw(toJs(payload(Shared(by: myId(), year: st.year, day: st.day, code: getValue("editor"), notes: @[]))))
  of "shared": linkSheet(a.restAfterWords(1))
  of "closesheet": sheet("")
  of "note":
    st.noteLine = toInt(a.word(1))
    renderView()
  of "addnote":
    let line = toInt(a.word(1))
    let text = getValue("note-text").strip
    if not takeName():
      setText("note-msg", "Pick a name first: letters, digits, - _ or . (up to 40).")
    elif text.len > 0:
      st.view.notes.add Note(line: line, by: myId(), text: text)
      saveLocalNotes()
      st.noteLine = 0
      renderView()
  of "delnote":
    let k = toInt(a.word(1), -1)
    if k >= st.linkNotes and k < st.view.notes.len:
      st.view.notes.delete k
      saveLocalNotes()
    renderView()
  of "discuss":
    shareRaw(toJs(payload(st.view)))
  of "fork": fork()
  of "unfork":
    let prev = hGet(toJs(key("code-before-fork")))
    if prev.len > 0:
      hSet(key("code"), prev)
      loadDay()
    sheet("")
  of "template":
    setValue("editor", starter.replace("DAY", $st.day))
    renderHighlight()
    saveAll()
  else: discard
