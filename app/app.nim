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
proc runRaw(code, input, mode: cstring) {.importjs: "H.run(#, #, #)".}
proc gotoLine(line, col: int) {.importjs: "H.gotoLine(#, #)".}
proc stdList(): string {.importjs: "H.stdList()".}
proc stdSrc(path: cstring): string {.importjs: "H.stdSrc(#)".}
proc scrollToId(id: cstring) {.importjs: "H.scrollTo(#)".}
proc nowYear(): int {.importjs: "new Date().getFullYear()".}
proc nowDay(): int {.importjs: "((d) => d.getMonth() === 11 ? Math.min(d.getDate(), 25) : 1)(new Date())".}

template toJs(s: string): cstring = (var tmp = s; toCString(tmp))
proc hSet(key, val: string) = hSetRaw(toJs(key), toJs(val))
proc setHtml(id, html: string) = setHtmlRaw(toJs(id), toJs(html))
proc setText(id, s: string) = setTextRaw(toJs(id), toJs(s))
proc setValue(id, s: string) = setValueRaw(toJs(id), toJs(s))
proc showTab(name: string) = showTabRaw(toJs(name))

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
  Mode = enum mTest, mInput
  App = object
    year, day: int
    tab: string
    loaded: bool
    loadText: string
    running: bool
    mode: Mode
    output: string
    compileText: string
    compileOk: bool
    compileMs, runMs, exitCode: int
    runErr: string
    stdPath: string
    stdIndex: seq[(string, Sym)]   # module path, symbol

var st = App(year: 2026, day: 1, tab: "code", loaded: false, loadText: "Loading Nimony…",
              running: false, mode: mTest, output: "", compileText: "", compileOk: true,
              compileMs: 0, runMs: 0, exitCode: 0, runErr: "", stdPath: "",
              stdIndex: @[])

proc key(field: string): string = "aoc-nimony/" & $st.year & "/" & $st.day & "/" & field

const starter = """import std/[syncio, strutils, sequtils, tables, sets, aoc]

# Advent of Code DAY, in Nimony. `lines()` reads input.txt: the example
# when you tap Test, your puzzle input when you tap Input.
# `int` is 32 bits on this target: use int64 for big answers.

proc solve() {.raises.} =
  let ls = lines()
  var p1, p2 = 0'i64
  for line in ls:
    let xs = ints(line)
    p1 += int64(xs.len)
  answer 1, p1
  answer 2, p2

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
  setHtml("aoc-link", "<a href=\"https://adventofcode.com/" & $st.year & "/day/" & $st.day &
    "\" target=\"_blank\" rel=\"noopener\">Puzzle text ↗</a>")

proc renderHighlight() =
  setHtml("hl", highlight(getValue("editor")))

proc loadDay() =
  setValue("editor", code())
  setValue("in-example", hGet(toJs(key("example"))))
  setValue("in-input", hGet(toJs(key("input"))))
  setValue("exp1", hGet(toJs(key("exp1"))))
  setValue("exp2", hGet(toJs(key("exp2"))))
  setValue("ans1", hGet(toJs(key("ans1"))))
  setValue("ans2", hGet(toJs(key("ans2"))))
  renderHeader()
  renderHighlight()
  hSet("aoc-nimony/last", $st.year & " " & $st.day)

proc saveAll() =
  hSet(key("code"), getValue("editor"))
  hSet(key("example"), getValue("in-example"))
  hSet(key("input"), getValue("in-input"))
  for f in ["exp1", "exp2", "ans1", "ans2"]:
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

proc renderOutput() =
  var h = ""
  let modeName = if st.mode == mTest: "example" else: "puzzle input"
  if st.running:
    h.add "<p class=\"status run\">Running on the " & modeName & "…</p>"
  elif not st.compileOk:
    h.add "<p class=\"status bad\">Did not compile <small>" & $st.compileMs & " ms</small></p>"
    h.add errorsHtml(st.compileText)
  elif st.compileMs > 0:
    let ok = st.exitCode == 0
    h.add "<p class=\"status " & (if ok: "ok" else: "bad") & "\">" &
      (if ok: "Ran on the " & modeName else: "Stopped with exit code " & $st.exitCode) &
      " <small>compile " & $st.compileMs & " ms · run " & $st.runMs & " ms</small></p>"
  if not st.running and st.compileOk and st.compileMs > 0:
    let answers = parsedAnswers(st.output)
    if answers.len > 0:
      h.add "<div class=\"answers\">"
      for (n, v) in answers:
        let expId = (if st.mode == mTest: "exp" else: "ans") & $n
        let expected = getValue(toJs(expId)).strip
        var verdict = ""
        var cls = "ans"
        if expected.len > 0:
          if expected == v:
            verdict = "<span class=\"tick\">✓ matches</span>"
            cls = "ans good"
          else:
            verdict = "<span class=\"cross\">✗ expected " & esc(expected) & "</span>"
            cls = "ans wrong"
        h.add "<div class=\"" & cls & "\"><span class=\"part\">Part " & $n & "</span><b>" & esc(v) &
          "</b>" & verdict & "<button class=\"copy\" data-copy=\"" & esc(v) & "\">Copy</button></div>"
      h.add "</div>"
  if st.output.len > 0:
    h.add "<h3 class=\"sub\">Output</h3><pre class=\"stdout\">" & esc(st.output) & "</pre>"
  if st.runErr.len > 0:
    h.add "<h3 class=\"sub\">Runtime</h3>" & errorsHtml(st.runErr)
  if h.len == 0:
    h = "<p class=\"empty\">Tap <b>Test</b> to run your code on the example, <b>Input</b> for your puzzle input.</p>"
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
Tap **Test** to run on the example you pasted in **Input**, **Input** to run on your puzzle input. Your program reads the chosen text as `input.txt`. Put the example's answers in the expected boxes and the output view checks them for you.

## The aoc module
`import std/aoc` gives `input()`, `lines()`, `blocks()` (split on blank lines), `grid()`, `ints(s)` and `ints64(s)` (every integer in a string), `answer(part, value)` and `run(solve)`, which reports an error instead of dying silently.

## Things that differ from Nim 2
- `int` is 32 bits on this wasm target. Use `int64` (`0'i64`, `ints64`) when an answer can pass 2 147 483 647.
- A proc that can fail (`parseInt`, `t[key]`, index checks) is `{.raises.}`, and its caller must be `{.raises.}` too or use `try`/`except`. Wrap your top level in `run solve`.
- Errors are `ErrorCode` values: `except ErrorCode as e: echo e`.
- No `strformat`, `sugar` or `strscans` yet: build strings with `&` and `$`.
- `result` must be initialised before `result.add`: write `result = @[]` or `result = ""` first.
- Generics need explicit instantiation more often: `initTable[string, int]()`.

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

# ---- running ------------------------------------------------------------------------------

proc startRun(mode: Mode) =
  if not st.loaded or st.running: return
  saveAll()
  let input = if mode == mTest: getValue("in-example") else: getValue("in-input")
  if input.len == 0:
    st.mode = mode
    st.output = ""
    st.compileMs = 0
    st.compileOk = true
    st.runErr = ""
    setHtml("output", "<p class=\"status bad\">No " & (if mode == mTest: "example" else: "puzzle input") &
      " yet.</p><p class=\"empty\">Paste it in the <button class=\"inline\" data-act=\"tab input\">Input</button> tab first.</p>")
    showTab("out")
    return
  st.mode = mode
  st.running = true
  st.output = ""
  st.runErr = ""
  st.compileText = ""
  st.compileOk = true
  renderOutput()
  showTab("out")
  runRaw(toJs(getValue("editor")), toJs(input), if mode == mTest: cstring"test" else: cstring"input")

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
    inputStats("in-example", "st-example")
    inputStats("in-input", "st-input")
  of "day":
    saveAll()
    let d = toInt(a.word(1))
    st.day = max(1, min(25, st.day + d))
    loadDay()
    st.output = ""
    st.compileMs = 0
    st.compileOk = true
    st.runErr = ""
    renderOutput()
    inputStats("in-example", "st-example")
    inputStats("in-input", "st-input")
  of "year":
    saveAll()
    st.year = max(2015, min(2030, st.year + toInt(a.word(1))))
    loadDay()
  of "hl": renderHighlight()
  of "save":
    saveAll()
    inputStats("in-example", "st-example")
    inputStats("in-input", "st-input")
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
  of "out":
    st.output.add a.restAfterWords(1)
    renderOutput()
  of "done":
    st.running = false
    st.exitCode = toInt(a.word(1))
    st.runMs = toInt(a.word(2))
    st.runErr = a.restAfterWords(3)
    renderOutput()
  of "stopped":
    st.running = false
    st.exitCode = -1
    st.runErr = "Stopped."
    renderOutput()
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
  of "template":
    setValue("editor", starter.replace("DAY", $st.day))
    renderHighlight()
    saveAll()
  else: discard
