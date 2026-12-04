## pecan: Possum-style parser combinators for Nimony.
##
## A port of the Possum parser language (github.com/mulias/possum_parser_language,
## by Elias Mulhall) to a Nimony library. A `Parser[T]` reads text and gives a
## typed Nim value `T`, where Possum gives JSON.
##
## Text is read byte by byte: `anyChar` is one byte, fine for ASCII inputs.

{.feature: "untyped".}
import std/[syncio, strutils, tables]

type
  Scan* = object
    ## The parsing state: the text, where we are, and the furthest failure.
    text*: string
    pos*: int
    far*: int        ## furthest position where a parser failed
    want*: string    ## what was expected there

  Parser*[T] = object
    ## Runs on a `Scan`: on success it writes `res`, moves `pos` and returns true;
    ## on failure it returns false and leaves `pos` where it was.
    run*: proc (s: var Scan; res: var T): bool {.closure.}

  Null* = object
    ## Possum's `null`: what `skip`, `succeed` and `endOfInput` return.
    unused: bool  # (an empty object trips the wasm backend)

proc expected*(s: var Scan; what: string): bool =
  ## Records a failure at the current position (for the error message), returns false.
  if s.pos > s.far or s.want.len == 0:
    s.far = s.pos
    s.want = what
  elif s.pos == s.far and not s.want.contains(what):
    s.want.add " or " & what
  result = false

# ---- merge: Possum's `+` on values ----------------------------------------------

proc merge*(a: var string; b: string) = a.add b
proc merge*(a: var int; b: int) = a = a + b
when sizeof(int) < 8:
  proc merge*(a: var int64; b: int64) = a = a + b
proc merge*(a: var bool; b: bool) = a = a or b
proc merge*(a: var Null; b: Null) = discard
proc merge*[T](a: var seq[T]; b: seq[T]) {.untyped.} =
  for x in b: a.add x
proc merge*[K, V](a: var Table[K, V]; b: Table[K, V]) {.untyped.} =
  for k, v in pairs(b): a[k] = v

# ---- literals and character classes ------------------------------------------------

proc str*(lit: string): Parser[string] =
  ## Possum `"abc"`: exactly this text.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    if s.text.continuesWith(lit, s.pos):
      s.pos += lit.len
      res = lit
      return true
    result = s.expected("\"" & lit.escape("", "") & "\""))

converter toParser*(lit: string): Parser[string] =
  ## A string literal is a parser wherever a `Parser[string]` is expected.
  {.cast(noSideEffect).}:
    result = str(lit)

proc charIn*(cs: set[char]; what: string): Parser[string] =
  ## One character from `cs`, returned as a string.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    if s.pos < s.text.len and s.text[s.pos] in cs:
      res = $s.text[s.pos]
      inc s.pos
      return true
    result = s.expected(what))

proc charRange*(a, b: char): Parser[string] =
  ## Possum `"a".."z"`: one character in the range.
  charIn({a..b}, "'" & $a & "'..'" & $b & "'")

proc charsIn*(cs: set[char]; what: string): Parser[string] =
  ## One or more characters from `cs` (a fast `many(charIn(cs))`).
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    var i = s.pos
    while i < s.text.len and s.text[i] in cs: inc i
    if i == s.pos: return s.expected(what)
    res = s.text.substr(s.pos, i - 1)
    s.pos = i
    result = true)

template anyChar*: Parser[string] = charIn({'\0'..'\255'}, "any character")
template ascii*: Parser[string] = charIn({'\0'..'\127'}, "an ASCII character")
template alpha*: Parser[string] = charIn({'a'..'z', 'A'..'Z'}, "a letter")
template alphas*: Parser[string] = charsIn({'a'..'z', 'A'..'Z'}, "letters")
template lower*: Parser[string] = charIn({'a'..'z'}, "a lower-case letter")
template lowers*: Parser[string] = charsIn({'a'..'z'}, "lower-case letters")
template upper*: Parser[string] = charIn({'A'..'Z'}, "an upper-case letter")
template uppers*: Parser[string] = charsIn({'A'..'Z'}, "upper-case letters")
template numeral*: Parser[string] = charIn({'0'..'9'}, "a numeral")
template numerals*: Parser[string] = charsIn({'0'..'9'}, "numerals")
template alnum*: Parser[string] = charIn({'a'..'z', 'A'..'Z', '0'..'9'}, "a letter or numeral")
template alnums*: Parser[string] = charsIn({'a'..'z', 'A'..'Z', '0'..'9'}, "letters or numerals")
template word*: Parser[string] = charsIn({'a'..'z', 'A'..'Z', '0'..'9', '_', '-'}, "a word")
template token*: Parser[string] = charsIn({'\33'..'\255'}, "a token")
template space*: Parser[string] = charIn({' ', '\t'}, "a space")
template spaces*: Parser[string] = charsIn({' ', '\t'}, "spaces")
template whitespace*: Parser[string] = charsIn({' ', '\t', '\n', '\r'}, "whitespace")
template ws*: Parser[string] = whitespace

proc newlineImpl(): Parser[string] =
  ## One line break: "\n", "\r\n" or "\r".
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    if s.text.continuesWith("\r\n", s.pos):
      s.pos += 2; res = "\r\n"; return true
    if s.pos < s.text.len and s.text[s.pos] in {'\n', '\r'}:
      res = $s.text[s.pos]; inc s.pos; return true
    result = s.expected("a newline"))

template newline*: Parser[string] = newlineImpl()

template nl*: Parser[string] = newlineImpl()

proc newlinesImpl(): Parser[string] =
  ## One or more line breaks.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    var i = s.pos
    while i < s.text.len and s.text[i] in {'\n', '\r'}: inc i
    if i == s.pos: return s.expected("newlines")
    res = s.text.substr(s.pos, i - 1)
    s.pos = i
    result = true)

template newlines*: Parser[string] = newlinesImpl()

template nls*: Parser[string] = newlinesImpl()

proc lineImpl(): Parser[string] =
  ## Everything up to the end of the line (not the newline itself); may be empty.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    var i = s.pos
    while i < s.text.len and s.text[i] notin {'\n', '\r'}: inc i
    res = s.text.substr(s.pos, i - 1)
    s.pos = i
    result = true)

template line*: Parser[string] = lineImpl()

# ---- numbers ------------------------------------------------------------------------

proc digitImpl(): Parser[int] =
  ## One numeral "0".."9", as a number.
  result = Parser[int](run: proc (s: var Scan; res: var int): bool {.closure.} =
    if s.pos < s.text.len and s.text[s.pos] in {'0'..'9'}:
      res = ord(s.text[s.pos]) - ord('0')
      inc s.pos
      return true
    result = s.expected("a digit"))

template digit*: Parser[int] = digitImpl()

proc integer64Impl(): Parser[int64] =
  ## A JSON integer: an optional "-", then "0" or digits not starting with "0".
  result = Parser[int64](run: proc (s: var Scan; res: var int64): bool {.closure.} =
    var i = s.pos
    var neg = false
    if i < s.text.len and s.text[i] == '-':
      neg = true; inc i
    if i >= s.text.len or s.text[i] notin {'0'..'9'}:
      return s.expected("an integer")
    var v = 0'i64
    if s.text[i] == '0':
      inc i
    else:
      while i < s.text.len and s.text[i] in {'0'..'9'}:
        v = v * 10 + int64(ord(s.text[i]) - ord('0'))
        inc i
    res = if neg: -v else: v
    s.pos = i
    result = true)

template integer64*: Parser[int64] = integer64Impl()

proc integerFrom(p: Parser[int64]): Parser[int] =
  result = Parser[int](run: proc (s: var Scan; res: var int): bool {.closure.} =
    var v = 0'i64
    result = p.run(s, v)
    if result: res = int(v))

proc integerImpl(): Parser[int] =
  ## Possum `integer` / `int`. On wasm32 `int` is 32 bits: use `integer64` for big numbers.
  integerFrom(integer64Impl())

template integer*: Parser[int] = integerImpl()

proc intRange*(lo, hi: int): Parser[int] =
  ## Possum `1..9`: one integer within the range (inclusive). Like Possum it reads at
  ## most as many digits as `hi` has, so `1..9` on "78" gives 7 and `70..80` gives 78.
  let most = len($abs(hi))
  result = Parser[int](run: proc (s: var Scan; res: var int): bool {.closure.} =
    var i = s.pos
    var neg = false
    if i < s.text.len and s.text[i] == '-' and lo < 0:
      neg = true; inc i
    var n = 0
    while n < most and i + n < s.text.len and s.text[i + n] in {'0'..'9'}: inc n
    while n > 0:   # the longest prefix that is in the range
      var v = 0
      for k in 0 ..< n: v = v * 10 + (ord(s.text[i + k]) - ord('0'))
      if neg: v = -v
      if v >= lo and v <= hi:
        res = v
        s.pos = i + n
        return true
      dec n
    result = s.expected("an integer in " & $lo & ".." & $hi))

proc hexDigitImpl(): Parser[int] =
  ## One hex numeral, as a number 0..15.
  result = Parser[int](run: proc (s: var Scan; res: var int): bool {.closure.} =
    if s.pos < s.text.len:
      let c = s.text[s.pos]
      case c
      of '0'..'9': res = ord(c) - ord('0')
      of 'a'..'f': res = ord(c) - ord('a') + 10
      of 'A'..'F': res = ord(c) - ord('A') + 10
      else: return s.expected("a hex digit")
      inc s.pos
      return true
    result = s.expected("a hex digit"))

template hexDigit*: Parser[int] = hexDigitImpl()

# ---- skip: any parser, or a string, as a parser of Null --------------------------------

proc skip*[T](p: Parser[T]): Parser[Null] {.untyped.} =
  ## Match `p`, forget its value.
  result = Parser[Null](run: proc (s: var Scan; res: var Null): bool {.closure.} =
    var x = default(T)
    p.run(s, x))

proc skip*(p: Parser[Null]): Parser[Null] = p
proc skip*(lit: string): Parser[Null] = skip(str(lit))

# ---- composing: Possum's infix operators ---------------------------------------------

proc takeRight[A, B, N](a: A; b: Parser[B]; sa: Parser[N]): Parser[B] {.untyped.} =
  result = Parser[B](run: proc (s: var Scan; res: var B): bool {.closure.} =
    let start = s.pos
    var x = default(N)
    if sa.run(s, x) and b.run(s, res): return true
    s.pos = start
    result = false)

proc `*>`*[A, B](a: A; b: Parser[B]): Parser[B] {.untyped.} =
  ## Possum `a > b` ("take right"): match `a` then `b`, keep `b`.
  ## `a` may be a parser or a string.
  takeRight(a, b, skip(a))

proc takeLeft[A, B, N](a: Parser[A]; b: B; sb: Parser[N]): Parser[A] {.untyped.} =
  result = Parser[A](run: proc (s: var Scan; res: var A): bool {.closure.} =
    let start = s.pos
    var y = default(N)
    if a.run(s, res) and sb.run(s, y): return true
    s.pos = start
    result = false)

proc `<*`*[A, B](a: Parser[A]; b: B): Parser[A] {.untyped.} =
  ## Possum `a < b` ("take left"): match `a` then `b`, keep `a`.
  ## `b` may be a parser or a string.
  takeLeft(a, b, skip(b))

proc `|`*[T](a, b: Parser[T]): Parser[T] {.untyped.} =
  ## Possum `a | b`: try `a`, and if it fails try `b` from the same place.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    a.run(s, res) or b.run(s, res))

proc `|`*(a, b: Parser[string]): Parser[string] =
  ## `"a" | "b"`: both strings.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    a.run(s, res) or b.run(s, res))

proc `+`*[T](a, b: Parser[T]): Parser[T] {.untyped.} =
  ## Possum `a + b`: match both and merge the values (join strings and seqs, add numbers).
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    var y = default(T)
    if a.run(s, res) and b.run(s, y):
      merge(res, y)
      return true
    s.pos = start
    result = false)

proc `+`*[T](a: Parser[T]; b: Parser[Null]): Parser[T] {.untyped.} =
  ## `null` merges with anything: `p + skip(q)` keeps the value of `p`.
  a <* b

proc `+`*[T](a: Parser[Null]; b: Parser[T]): Parser[T] {.untyped.} =
  ## `skip(q) + p` keeps the value of `p`.
  a *> b

proc `+`*(a, b: Parser[Null]): Parser[Null] =
  ## Both skipped: still nothing.
  a *> b

proc `$`*[A, V](p: Parser[A]; v: V): Parser[V] {.untyped.} =
  ## Possum `p $ V` ("return"): match `p`, give `v`.
  result = Parser[V](run: proc (s: var Scan; res: var V): bool {.closure.} =
    var x = default(A)
    if p.run(s, x):
      res = v
      return true
    result = false)

proc `+`*(a, b: Parser[string]): Parser[string] =
  ## `"a" + "b"`: both strings.
  result = Parser[string](run: proc (s: var Scan; res: var string): bool {.closure.} =
    let start = s.pos
    var y = ""
    if a.run(s, res) and b.run(s, y):
      res.add y
      return true
    s.pos = start
    result = false)

proc `$`*[V](lit: string; v: V): Parser[V] {.untyped.} =
  ## `"do()" $ true`.
  str(lit) $ v

proc map*[A, B](p: Parser[A]; f: proc (a: A): B {.closure.}): Parser[B] {.untyped.} =
  ## Match `p` and transform its value with `f`.
  result = Parser[B](run: proc (s: var Scan; res: var B): bool {.closure.} =
    var x = default(A)
    if p.run(s, x):
      res = f(x)
      return true
    result = false)

proc check*[T](p: Parser[T]; ok: proc (x: T): bool {.closure.}; what: string): Parser[T] {.untyped.} =
  ## Possum `p -> Pattern` used as a test: match `p`, then fail unless `ok(value)`.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    if p.run(s, res) and ok(res): return true
    s.pos = start
    result = s.expected(what))

proc andThen*[A, B](p: Parser[A]; f: proc (a: A): Parser[B] {.closure.}): Parser[B] {.untyped.} =
  ## Possum `p -> A & next(A)`: the value of `p` chooses the next parser.
  result = Parser[B](run: proc (s: var Scan; res: var B): bool {.closure.} =
    let start = s.pos
    var x = default(A)
    if p.run(s, x) and f(x).run(s, res): return true
    s.pos = start
    result = false)

proc cond*[A, T](c: Parser[A]; then, otherwise: Parser[T]): Parser[T] {.untyped.} =
  ## Possum `c ? then : otherwise`: if `c` matches go on with `then`, else try `otherwise`.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    var x = default(A)
    if c.run(s, x):
      if then.run(s, res): return true
      s.pos = start
      return false
    result = otherwise.run(s, res))

# ---- combinators ----------------------------------------------------------------------

proc repeatSkip[T](p: Parser[T]; n: int): Parser[T] {.untyped.} =
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    res = default(T)
    var x = default(T)
    for i in 0 ..< n:
      if not p.run(s, x):
        s.pos = start
        return false
      merge(res, x)
      x = default(T)
    result = true)

proc `*`*[T](p: Parser[T]; n: int): Parser[T] {.untyped.} =
  ## Possum `p * N`: `p` exactly `n` times, values merged.
  repeatSkip(p, n)

proc constant*[T](v: T): Parser[T] {.untyped.} =
  ## Possum `const(C)`: match nothing, give `v`.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    res = v
    result = true)

proc succeedImpl(): Parser[Null] =
  ## Match nothing, give `Null`.
  result = Parser[Null](run: proc (s: var Scan; res: var Null): bool {.closure.} = true)

template succeed*: Parser[Null] = succeedImpl()

proc endOfInputImpl(): Parser[Null] =
  ## Possum `end_of_input` / `end`: only at the end of the text.
  result = Parser[Null](run: proc (s: var Scan; res: var Null): bool {.closure.} =
    if s.pos >= s.text.len: return true
    result = s.expected("the end of input"))

template endOfInput*: Parser[Null] = endOfInputImpl()

template eoi*: Parser[Null] = endOfInputImpl()


proc maybe*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## `p`, or match nothing and give the empty value (Possum's `null`).
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    if not p.run(s, res): res = default(T)
    result = true)

proc withDefault*[T](p: Parser[T]; d: T): Parser[T] {.untyped.} =
  ## Possum `default(p, D)`: `p`, or match nothing and give `d`.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    if not p.run(s, res): res = d
    result = true)

proc peek*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## Match `p` without moving forward.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    result = p.run(s, res)
    s.pos = start)

proc unlessSkip[T, E, N](p: Parser[T]; excluded: E; ex: Parser[N]): Parser[T] {.untyped.} =
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    var x = default(N)
    if ex.run(s, x):
      s.pos = start
      return false
    result = p.run(s, res))

proc unless*[T, E](p: Parser[T]; excluded: E): Parser[T] {.untyped.} =
  ## `p`, but fail where `excluded` would match.
  unlessSkip(p, excluded, skip(excluded))

proc many*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## Possum `many(p)`: one or more `p`, values merged ("ab" + "c" = "abc", 1 + 2 = 3).
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    if not p.run(s, res): return false
    var x = default(T)
    var at = s.pos
    while p.run(s, x) and s.pos > at:
      merge(res, x)
      x = default(T)
      at = s.pos
    s.pos = at
    result = true)

proc maybeMany*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## Zero or more `p`, merged.
  maybe(many(p))


proc manySepSkip[T, S, N](p: Parser[T]; sep: S; sk: Parser[N]): Parser[T] {.untyped.} =
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    if not p.run(s, res): return false
    var x = default(T)
    var y = default(N)
    var at = s.pos
    while sk.run(s, y) and p.run(s, x) and s.pos > at:
      merge(res, x)
      x = default(T)
      at = s.pos
    s.pos = at
    result = true)

proc manySep*[T, S](p: Parser[T]; sep: S): Parser[T] {.untyped.} =
  ## One or more `p` with `sep` between, values merged.
  manySepSkip(p, sep, skip(sep))

proc maybeManySep*[T, S](p: Parser[T]; sep: S): Parser[T] {.untyped.} =
  ## Zero or more `p` with `sep` between, merged.
  maybe(manySep(p, sep))

proc manyUntil*[T, E](p: Parser[T]; stop: E): Parser[T] {.untyped.} =
  ## One or more `p`, merged, that must be followed by `stop` (not consumed).
  many(unless(p, stop)) <* peek(skip(stop))

proc charsUntil*[E](stop: E): Parser[string] {.untyped.} =
  ## Possum `chars_until(stop)`: one or more characters, up to `stop` (not consumed).
  manyUntil(anyChar, stop)

proc find*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## Skip characters until `p` matches, give its value.
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    while s.pos <= s.text.len:
      if p.run(s, res): return true
      inc s.pos
    s.pos = start
    result = false)

proc findBeforeSkip[T, E, N](p: Parser[T]; stop: E; st: Parser[N]): Parser[T] {.untyped.} =
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    let start = s.pos
    var x = default(N)
    while s.pos <= s.text.len:
      if p.run(s, res): return true
      let at = s.pos
      if st.run(s, x):
        s.pos = start
        return false
      s.pos = at + 1
    s.pos = start
    result = false)

proc findBefore*[T, E](p: Parser[T]; stop: E): Parser[T] {.untyped.} =
  ## Like `find(p)`, but fail if `stop` comes first.
  findBeforeSkip(p, stop, skip(stop))

proc surround*[T, F](p: Parser[T]; fill: F): Parser[T] {.untyped.} =
  ## `fill`, `p`, `fill` again: give `p`.
  fill *> p <* fill

proc oneOrBoth*[T](a, b: Parser[T]): Parser[T] {.untyped.} =
  ## `a + b`, or else `a`, or else `b`.
  (a + b) | a | b

type LazyCell*[T] = ref object  ## the state of a `lazy` parser
  built*: bool
  p*: Parser[T]

proc lazyIn[T, C](make: proc (): Parser[T] {.closure.}; cell: C): Parser[T] {.untyped.} =
  result = Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} =
    if not cell.built:
      cell.p = make()
      cell.built = true
    result = cell.p.run(s, res))

proc lazy*[T](make: proc (): Parser[T] {.closure.}): Parser[T] {.untyped.} =
  ## A parser built the first time it runs: lets a parser use itself (recursion).
  ## (The cell is passed as a generic parameter: see "What Nimony taught me" in the devlog.)
  lazyIn(make, LazyCell[T](built: false,
    p: Parser[T](run: proc (s: var Scan; res: var T): bool {.closure.} = false)))

# ---- arrays (seq), tuples and tables -----------------------------------------------------

proc arraySepSkip[T, S, N](elem: Parser[T]; sep: S; sk: Parser[N]): Parser[seq[T]] {.untyped.} =
  result = Parser[seq[T]](run: proc (s: var Scan; res: var seq[T]): bool {.closure.} =
    var x = default(T)
    if not elem.run(s, x): return false
    res = @[x]
    var y = default(N)
    var at = s.pos
    while sk.run(s, y):
      x = default(T)
      if not elem.run(s, x) or s.pos == at: break
      res.add x
      at = s.pos
    s.pos = at
    result = true)

proc arraySep*[T, S](elem: Parser[T]; sep: S): Parser[seq[T]] {.untyped.} =
  ## Possum `array_sep(elem, sep)`: one or more `elem` with `sep` between, as a seq.
  arraySepSkip(elem, sep, skip(sep))

proc arrayOf*[T](elem: Parser[T]): Parser[seq[T]] {.untyped.} =
  ## Possum `array(elem)`: one or more `elem`, as a seq.
  arraySep(elem, succeedImpl())

proc maybeArraySep*[T, S](elem: Parser[T]; sep: S): Parser[seq[T]] {.untyped.} =
  ## Zero or more `elem` with `sep` between.
  maybe(arraySep(elem, sep))

proc maybeArray*[T](elem: Parser[T]): Parser[seq[T]] {.untyped.} =
  ## Zero or more `elem`.
  maybe(arrayOf(elem))

proc arrayUntil*[T, E](elem: Parser[T]; stop: E): Parser[seq[T]] {.untyped.} =
  ## One or more `elem`, that must be followed by `stop` (not consumed).
  arrayOf(unless(elem, stop)) <* peek(skip(stop))

proc findAll*[T](p: Parser[T]): Parser[seq[T]] {.untyped.} =
  ## Every match of `p` in the rest of the input; fails if there is none.
  result = Parser[seq[T]](run: proc (s: var Scan; res: var seq[T]): bool {.closure.} =
    res = @[]
    var x = default(T)
    while s.pos <= s.text.len:
      let at = s.pos
      if p.run(s, x) and s.pos > at:
        res.add x
        x = default(T)
      else:
        s.pos = at + 1
    s.pos = s.text.len
    result = res.len > 0)

proc tupleOfSkip[T, S, N](elem: Parser[T]; sep: S; n: int; sk: Parser[N]): Parser[seq[T]] {.untyped.} =
  result = Parser[seq[T]](run: proc (s: var Scan; res: var seq[T]): bool {.closure.} =
    let start = s.pos
    res = @[]
    var y = default(N)
    for i in 0 ..< n:
      var x = default(T)
      if (i > 0 and not sk.run(s, y)) or not elem.run(s, x):
        s.pos = start
        return false
      res.add x
    result = true)

proc tupleOf*[T, S](elem: Parser[T]; sep: S; n: int): Parser[seq[T]] {.untyped.} =
  ## Possum `tuple_sep(elem, sep, N)`: exactly `n` elements with `sep` between.
  tupleOfSkip(elem, sep, n, skip(sep))

proc tuple2*[A, B](a: Parser[A]; b: Parser[B]): Parser[tuple[a: A, b: B]] {.untyped.} =
  ## `a` then `b`, as a pair.
  result = Parser[tuple[a: A, b: B]](run: proc (s: var Scan; res: var tuple[a: A, b: B]): bool {.closure.} =
    let start = s.pos
    if a.run(s, res.a) and b.run(s, res.b): return true
    s.pos = start
    result = false)

proc tuple2Sep*[A, S, B](a: Parser[A]; sep: S; b: Parser[B]): Parser[tuple[a: A, b: B]] {.untyped.} =
  ## Possum `tuple2_sep(a, sep, b)`: `a`, `sep`, `b`, as a pair.
  tuple2(a <* sep, b)

proc tuple3*[A, B, C](a: Parser[A]; b: Parser[B]; c: Parser[C]): Parser[tuple[a: A, b: B, c: C]] {.untyped.} =
  ## `a`, `b`, `c` in order, as a triple.
  result = Parser[tuple[a: A, b: B, c: C]](run: proc (s: var Scan; res: var tuple[a: A, b: B, c: C]): bool {.closure.} =
    let start = s.pos
    if a.run(s, res.a) and b.run(s, res.b) and c.run(s, res.c): return true
    s.pos = start
    result = false)

proc tuple3Sep*[A, S1, B, S2, C](a: Parser[A]; sep1: S1; b: Parser[B];
                                 sep2: S2; c: Parser[C]): Parser[tuple[a: A, b: B, c: C]] {.untyped.} =
  ## Possum `tuple3_sep(a, sep1, b, sep2, c)`.
  tuple3(a <* sep1, b <* sep2, c)

proc rows*[T, C, R](elem: Parser[T]; colSep: C; rowSep: R): Parser[seq[seq[T]]] {.untyped.} =
  ## Possum `rows(elem, col_sep, row_sep)` (was `table_sep`): a seq of rows.
  arraySep(arraySep(elem, colSep), rowSep)

proc transpose*[T](rs: seq[seq[T]]; pad: T): seq[seq[T]] {.untyped.} =
  ## Rows become columns; short rows are padded with `pad`.
  result = @[]
  var w = 0
  for r in rs: w = max(w, r.len)
  for j in 0 ..< w:
    var col: seq[T] = @[]
    for r in rs: col.add(if j < r.len: r[j] else: pad)
    result.add col

proc rowsPadded*[T, C, R](elem: Parser[T]; colSep: C; rowSep: R; pad: T): Parser[seq[seq[T]]] {.untyped.} =
  ## Like `rows`, with short rows padded with `pad`.
  rows(elem, colSep, rowSep).map(proc (rs: seq[seq[T]]): seq[seq[T]] {.closure.} =
    transpose(transpose(rs, pad), pad))

proc columnsPadded*[T, C, R](elem: Parser[T]; colSep: C; rowSep: R; pad: T): Parser[seq[seq[T]]] {.untyped.} =
  ## Possum `columns_padded`: a seq of columns, short ones padded with `pad`.
  rows(elem, colSep, rowSep).map(proc (rs: seq[seq[T]]): seq[seq[T]] {.closure.} =
    transpose(rs, pad))

proc columns*[T, C, R](elem: Parser[T]; colSep: C; rowSep: R): Parser[seq[seq[T]]] {.untyped.} =
  ## Possum `columns(elem, col_sep, row_sep)`: a seq of columns.
  columnsPadded(elem, colSep, rowSep, default(T))

proc objectSep*[K, P, V, S](key: Parser[K]; pairSep: P; value: Parser[V];
                            sep: S): Parser[Table[K, V]] {.untyped.} =
  ## Possum `object_sep(key, pair_sep, value, sep)`: a table, later keys overwrite.
  arraySep(tuple2Sep(key, pairSep, value), sep).map(
    proc (kvs: seq[tuple[a: K, b: V]]): Table[K, V] {.closure.} =
      result = initTable[K, V]()
      for kv in kvs: result[kv.a] = kv.b)

proc objectOf*[K, V](key: Parser[K]; value: Parser[V]): Parser[Table[K, V]] {.untyped.} =
  ## Possum `object(key, value)`.
  objectSep(key, succeedImpl(), value, succeedImpl())

# ---- parser blocks: Possum's `p -> A & q -> B $ {...}` ------------------------------------

proc valueOf*[T](p: Parser[T]): T {.untyped.} = default(T)
proc asParser*[T](p: Parser[T]): Parser[T] {.untyped.} = p
proc asParser*(lit: string): Parser[string] = str(lit)
proc runOn*[T](p: Parser[T]; s: var Scan; res: var T): bool {.untyped.} = p.run(s, res)

template parser*(T, body: untyped): untyped =
  ## A parser written as steps, giving the value of its last expression:
  ##
  ##   let point = parser(Point):
  ##     let x = take integer   # Possum `int -> X`
  ##     match ","              # Possum `& "," &`
  ##     let y = take integer
  ##     Point(x: x, y: y)      # Possum `$ {"x": X, "y": Y}`
  ##
  ## If a step fails the whole block fails and goes back to where it started.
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

# ---- scanning by hand: the same Scan, no closures ------------------------------------------

proc initScan*(text: string): Scan =
  ## A scan at the start of `text`, for parsing step by step with `lit` and `get`.
  Scan(text: text, pos: 0, far: 0, want: "")

proc lit*(s: var Scan; text: string): bool =
  ## Reads `text` if it comes next.
  if s.text.continuesWith(text, s.pos):
    s.pos += text.len
    return true
  result = s.expected("\"" & text & "\"")

proc get*[T](s: var Scan; p: Parser[T]; x: var T): bool {.untyped.} =
  ## Runs `p` here and writes its value into `x`.
  p.run(s, x)

proc atEnd*(s: Scan): bool = s.pos >= s.text.len
  ## True when everything has been read.

# ---- running a parser ---------------------------------------------------------------------

proc input*[T](p: Parser[T]): Parser[T] {.untyped.} =
  ## Possum `input(p)`: strip surrounding whitespace, and `p` must read everything.
  maybe(whitespace) *> p <* maybe(whitespace) <* endOfInputImpl()

proc errorMessage*(s: Scan): string =
  ## "line 3, column 7: expected ..." with the line and a caret under the spot.
  var line = 1
  var lineStart = 0
  for i in 0 ..< min(s.far, s.text.len):
    if s.text[i] == '\n':
      inc line
      lineStart = i + 1
  var lineEnd = lineStart
  while lineEnd < s.text.len and s.text[lineEnd] notin {'\n', '\r'}: inc lineEnd
  let col = s.far - lineStart + 1
  result = "line " & $line & ", column " & $col & ": expected " & s.want & "\n" &
    "  " & s.text.substr(lineStart, lineEnd - 1) & "\n" & "  " & repeat(' ', col - 1) & "^"

proc tryParse*[T](p: Parser[T]; text: string; res: var T; err: var string): bool {.untyped.} =
  ## Runs `p` on `text`; on failure `err` says where and what was expected.
  var s = Scan(text: text, pos: 0, far: 0, want: "")
  result = p.run(s, res)
  if not result: err = errorMessage(s)

# ---- values as JSON: what Possum would print ------------------------------------------------

proc toJson*(x: string): string =
  result = "\""
  for c in x:
    case c
    of '"': result.add "\\\""
    of '\\': result.add "\\\\"
    of '\n': result.add "\\n"
    of '\r': result.add "\\r"
    of '\t': result.add "\\t"
    else: result.add c
  result.add '"'

proc toJson*(x: int): string = $x
when sizeof(int) < 8:
  proc toJson*(x: int64): string = $x
proc toJson*(x: bool): string = (if x: "true" else: "false")
proc toJson*(x: Null): string = "null"

proc toJson*[T](xs: seq[T]): string {.untyped.} =
  result = "["
  for i in 0 ..< xs.len:
    if i > 0: result.add ", "
    result.add toJson(xs[i])
  result.add "]"

proc toJson*[A, B](t: tuple[a: A, b: B]): string {.untyped.} =
  "[" & toJson(t.a) & ", " & toJson(t.b) & "]"

proc toJson*[A, B, C](t: tuple[a: A, b: B, c: C]): string {.untyped.} =
  "[" & toJson(t.a) & ", " & toJson(t.b) & ", " & toJson(t.c) & "]"

proc toJson*[T: object](x: T): string {.untyped.} =
  ## Any object, as a JSON object of its fields. Define your own `toJson` for a
  ## type to print it differently (a tree as nested arrays, say).
  result = "{"
  var first = true
  for k, v in fieldPairs(x):
    if not first: result.add ", "
    first = false
    result.add toJson(k) & ": " & toJson(v)
  result.add "}"

proc toJson*[K, V](t: Table[K, V]): string {.untyped.} =
  result = "{"
  var first = true
  for k, v in pairs(t):
    if not first: result.add ", "
    first = false
    when K is string: result.add toJson(k)
    else: result.add "\"" & toJson(k) & "\""
    result.add ": " & toJson(v)
  result.add "}"

proc show*[T](p: Parser[T]; text: string): string {.untyped.} =
  ## What `p` makes of `text`, as Possum would print it: the value as JSON
  ## (see `toJson`), or the parse error. Handy with `echo` while writing a parser.
  var res = default(T)
  var err = ""
  if tryParse(p, text, res, err): toJson(res)
  else: "Parse error at " & err

proc parse*[T](p: Parser[T]; text: string): T {.untyped, raises.} =
  ## Runs `p` on `text` (like Possum, text after the match is ignored: wrap in
  ## `input(p)` to require all of it). On failure prints where and raises `SyntaxError`.
  result = default(T)
  var err = ""
  if not tryParse(p, text, result, err):
    echo "Parse error at ", err
    raise SyntaxError
