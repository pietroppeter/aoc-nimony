import std/[syncio, pecan]
# One line per parser: `#| section | pecan | Possum | what it does`, then an `echo show(...)`.
#| Text | `"abc"`, `str("abc")` | `"abc"` | exactly this text
echo show("ab", "abc")
#| Text | `charRange(a, b)` | `"a".."z"` | one character in a range
echo show(charRange('a', 'f'), "cat")
#| Text | `charIn(set, what)` | – | one character from a Nim set (`what` names it in errors)
echo show(charIn({'#', '.'}, "a cell"), "#..")
#| Text | `charsIn(set, what)` | – | one or more characters from a set
echo show(charsIn({'#', '.'}, "cells"), "#..#x")
#| Text | `anyChar` | `char` | one character (a byte)
echo show(anyChar, "xyz")
#| Text | `ascii` | `ascii` | one ASCII character
echo show(ascii, "xyz")
#| Text | `alpha`, `alphas` | `alpha`, `alphas` | one letter, one or more letters
echo show(alphas, "abc12")
#| Text | `lower`, `lowers` | `lower`, `lowers` | lower-case letters
echo show(lowers, "abcDE")
#| Text | `upper`, `uppers` | `upper`, `uppers` | upper-case letters
echo show(uppers, "ABcd")
#| Text | `numeral`, `numerals` | `numeral`, `numerals` | digits, as text
echo show(numerals, "0042x")
#| Text | `alnum`, `alnums` | `alnum`, `alnums` | letters and digits
echo show(alnums, "a1b2-c")
#| Text | `word` | `word` | letters, digits, `_` and `-`
echo show(word, "a_b-c d")
#| Text | `token` | `token` | anything up to whitespace
echo show(token, "x=1; y")
#| Text | `line` | `line` | the rest of the line (maybe empty)
echo show(line, "first\nsecond")
#| Text | `charsUntil(stop)` | `chars_until(stop)` | characters up to `stop`
echo show(charsUntil(" -> "), "abc -> def")
#| Whitespace | `space`, `spaces` | `space`, `spaces` | blanks on a line
echo show(spaces, "  \tx")
#| Whitespace | `newline`, `nl` | `newline`, `nl` | one line break
echo show(nl, "\nx")
#| Whitespace | `newlines`, `nls` | `newlines`, `nls` | one or more line breaks
echo show(nls, "\n\n\nx")
#| Whitespace | `whitespace`, `ws` | `whitespace`, `ws` | blanks and line breaks
echo show(ws, " \n x")
#| Numbers | `digit` | `digit` | one digit, as a number
echo show(digit, "75")
#| Numbers | `integer` | `integer`, `int` | an integer with its sign (`int`: 32 bits in the app)
echo show(integer, "-12x")
#| Numbers | `integer64` | – | an integer as `int64`
echo show(integer64, "9876543210")
#| Numbers | `intRange(lo, hi)` | `1..9` | one integer in a range
echo show(intRange(1, 9), "78")
#| Numbers | `hexDigit` | `hex_digit` | one hex digit, as a number
echo show(hexDigit, "c")
#| Operators | `a \| b` | `a \| b` | `a`, or else `b`
echo show("on" | "off", "off")
#| Operators | `a *> b` | `a > b` | both, keep `b`
echo show("x=" *> integer, "x=5")
#| Operators | `a <* b` | `a < b` | both, keep `a`
echo show(integer <* "%", "50%")
#| Operators | `a + b` | `a + b` | both, values merged
echo show(alpha + numeral, "a7")
#| Operators | `p $ v` | `p $ V` | `p`, give `v`
echo show("#" $ 1, "#")
#| Operators | `p * n` | `p * N` | `p` exactly `n` times, merged
echo show(digit * 3, "12345")
#| Values | `p.map(f)` | `p -> X $ F(X)` | transform the value
echo show(integer.map(proc (x: int): int {.closure.} = x * x), "12")
#| Values | `p.check(ok, what)` | `p -> Pattern` | fail unless `ok(value)`
echo show(integer.check(proc (x: int): bool {.closure.} = x > 0, "a positive number"), "0")
#| Values | `p.andThen(f)` | `p -> X & q(X)` | the value picks the next parser
echo show((digit <* ":").andThen(proc (n: int): Parser[seq[string]] {.closure.} = tupleOf(alpha, "", n)), "2:abc")
#| Values | `cond(c, a, b)` | `c ? a : b` | if `c` matches then `a`, else `b`
echo show(cond("-", integer, constant(0)), "x")
#| Values | `constant(v)` | `const(V)` | match nothing, give `v`
echo show(constant("hi"), "")
#| Values | `withDefault(p, d)` | `default(p, D)` | `p`, or else `d`
echo show(withDefault(integer, -1), "x")
#| Values | `parser(T): ...` | `p -> A & ... $ V` | steps with `take` and `match`, a value at the end
let area = parser(int):
  let a = take integer
  match "x"
  let b = take integer
  a * b
echo show(area, "6x7")
#| Combinators | `maybe(p)` | `maybe(p)` | `p`, or the empty value
echo show(maybe(integer), "x")
#| Combinators | `skip(p)` | `skip(p)` | `p`, value dropped (`Null`)
echo show(skip(integer), "12")
#| Combinators | `peek(p)` | `peek(p)` | `p`, without moving on
echo show(peek(alphas) + alpha, "abc")
#| Combinators | `unless(p, x)` | `unless(p, x)` | `p`, but not where `x` matches
echo show(many(unless(alpha, "z")), "abzab")
#| Combinators | `many(p)` | `many(p)` | one or more `p`, merged
echo show(many(digit), "123x")
#| Combinators | `maybeMany(p)` | `maybe_many(p)` | zero or more, merged
echo show(maybeMany(digit), "x")
#| Combinators | `manySep(p, sep)` | `many_sep(p, sep)` | one or more with `sep`, merged
echo show(manySep(digit, "+"), "1+2+3")
#| Combinators | `manyUntil(p, stop)` | `many_until(p, stop)` | one or more, merged, up to `stop`
echo show(manyUntil(alpha, "c"), "abcd")
#| Combinators | `find(p)` | `find(p)` | skip to the first match of `p`
echo show(find(integer), "id: 42")
#| Combinators | `findBefore(p, stop)` | `find_before(p, stop)` | like `find`, failing at `stop`
echo show(findBefore(integer, nl), "ab\n12")
#| Combinators | `findAll(p)` | `find_all(p)` | every match in the rest of the text
echo show(findAll(integer), "a1 b2 c3")
#| Combinators | `surround(p, fill)` | `surround(p, fill)` | `fill`, `p`, `fill`
echo show(surround(integer, "|"), "|7|")
#| Combinators | `oneOrBoth(a, b)` | `one_or_both(a, b)` | `a + b`, or `a`, or `b`
echo show(oneOrBoth(alphas, numerals), "42")
#| Combinators | `lazy(f)` | (recursion) | a parser that uses itself
echo show(lazy(proc (): Parser[int] {.closure.} = integer), "5")
#| Combinators | `succeed` | `succeed` | match nothing
echo show(succeed, "x")
#| Combinators | `endOfInput`, `eoi` | `end_of_input`, `end` | only at the end
echo show(integer <* eoi, "12")
#| Combinators | `input(p)` | `input(p)` | trims whitespace, `p` must read all
echo show(input(integer), " 12 \n")
#| Collections | `arrayOf(p)` | `array(p)` | one or more `p`, as a seq
echo show(arrayOf(digit), "123")
#| Collections | `arraySep(p, sep)` | `array_sep(p, sep)` | one or more with `sep` between
echo show(arraySep(integer, ", "), "1, 2, 3")
#| Collections | `arrayUntil(p, stop)` | `array_until(p, stop)` | one or more, up to `stop`
echo show(arrayUntil(alpha, "!"), "ab!c")
#| Collections | `maybeArray(p)`, `maybeArraySep(p, sep)` | `maybe_array`, `maybe_array_sep` | zero or more
echo show(maybeArraySep(integer, ","), "[]")
#| Collections | `tupleOf(p, sep, n)` | `tuple_sep(p, sep, N)` | exactly `n`, as a seq
echo show(tupleOf(integer, "x", 3), "2x3x4x5")
#| Collections | `tuple2(a, b)`, `tuple2Sep(a, sep, b)` | `tuple2`, `tuple2_sep` | a pair (fields `a`, `b`)
echo show(tuple2Sep(alphas, "=", integer), "x=5")
#| Collections | `tuple3(a, b, c)`, `tuple3Sep(a, s1, b, s2, c)` | `tuple3`, `tuple3_sep` | a triple (`a`, `b`, `c`)
echo show(tuple3Sep(integer, "x", integer, "x", integer), "2x3x4")
#| Collections | `rows(p, colSep, rowSep)` | `rows(p, col, row)` | a seq of rows
echo show(rows(digit, "", nl), "12\n34")
#| Collections | `rowsPadded(p, c, r, pad)` | `rows_padded` | rows, short ones padded
echo show(rowsPadded(digit, "", nl, 0), "12\n3")
#| Collections | `columns(p, c, r)`, `columnsPadded(...)` | `columns`, `columns_padded` | a seq of columns
echo show(columns(digit, "", nl), "12\n34")
#| Collections | `objectSep(k, pairSep, v, sep)` | `object_sep(...)` | a `Table`
echo show(objectSep(alphas, ":", integer, ","), "a:1,b:2")
#| Collections | `objectOf(k, v)` | `object(k, v)` | a `Table`, no separators
echo show(objectOf(alpha, digit), "a1b2")
#| Running | `parse(p, text)` | `possum` | the value, or print the error and raise `SyntaxError`
echo show(integer, "x")
#| Running | `show(p, text)` | `possum` | the value as JSON, or the error, as text
echo show(arraySep(integer, ","), "1,2")
