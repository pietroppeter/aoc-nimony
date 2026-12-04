## title: A Format button: nph, the Nim formatter, in the browser and taught Nimony
## summary: How the app's Format button works: arnetheduck's nph compiled to JavaScript with Nim 2, what the JS backend made us change in the Nim compiler's parser, and the three bits of Nimony syntax nph learned (1902 of 1904 Nimony files now format).
## tags: app, nph, formatter, nimony
## date: 2026-12-04
import std/strformat
import nimib
import tabelline, tabelline/nimib
import lib/post

nbInit
nbPost

const
  nphRepo = "https://github.com/arnetheduck/nph"
  nphAt = nphRepo & "/tree/2cacf6cc28116e4046e0b67a13545af5c4e756bd"
  repo = "https://github.com/pietroppeter/aoc-nimony"
  tools = repo & "/tree/main/tools/nph"
  nimony = "https://github.com/nim-lang/nimony"

nbLede: """
Typing on a phone, spacing is the first thing to go: `a+b`, `x:int`, a `for` squeezed on one line.
The app now has a **Format** button under the code. It runs [nph](""" & nphRepo & """), Jacek
Sieka's (arnetheduck) opinionated formatter for Nim, inside the page, with no server. This post is
how it got there: nph compiled to JavaScript, the places where the Nim compiler's parser assumes
real memory, and what nph needed to learn to read Nimony.
"""

nbTldr: """
- **The button.** Tap *Format*: the code is rewritten in nph's style and the button becomes *Undo
  format* until you type again. The first tap loads the formatter (215 KB gzipped, once); after
  that a day's solution formats in about 30 ms. Code that does not parse is left alone, with the
  parser's message under the button.
- **nph is the Nim compiler's parser plus a renderer**, so it needs a Nim 2 build, not Nimony. It
  compiles to JavaScript with `nim js` after about two dozen changes, almost all of them in the
  copy of the compiler: no files, no terminal, and no raw memory in JS.
- **Safety stays on.** As on the command line, the formatted code is parsed again by the Nim
  compiler's parser and must give the same tree as the original; otherwise nothing changes.
- **Nimony syntax.** On 1880 files of the Nimony repo, nph first failed on 49. Three small parser
  changes (sum types with a bare `case`, `concept of A, B`, typed tuple unpacking) fix 47; the
  two left are a source-code filter and a test that is meant not to parse.
"""

nbToc @[
  ("button", "The button"),
  ("nph", "What nph is"),
  ("js", "nph in the browser"),
  ("nimony", "Teaching nph some Nimony"),
  ("numbers", "How well it does"),
  ("build", "Rebuilding it"),
  ("sources", "Sources"),
]

# ============================================================================================
nbChapter("button", "The button")

nbText: """
*Format* sits next to *Copy code* under the editor. It formats the whole file, keeps the scroll
position, and saves. Here is what it does to a squeezed Advent of Code solution:
"""

nbFormat "day"

nbText: """
Every one-line `for` gets its body on its own line, operators and colons get their spaces, and
`a.add ...; b.add ...` becomes two statements. That is nph's style, not a choice made for the app:
nph has almost no options, on purpose, so that all nph-formatted code looks the same.

When the code does not parse, nothing changes and the parser's message shows under the button:
"""

nbFormat "broken"

nbNote(nkCareful, """
nph checks syntax only. A file that formats can still fail to compile: types, names and imports
are Nimony's job, when you tap *Test*.
""")

# ============================================================================================
nbChapter("nph", "What nph is")

nbText: &"""
[nph]({nphRepo}) (version 0.7.0 here) is a formatter in the style of Python's Black: one way to
lay out code, decided by the tool. Inside, it is three parts:

- **A parser**: a fork of the Nim 2.2 compiler's lexer and parser (`phlexer`, `phparser`), changed
  to keep the comments and the spacing that the compiler's own parser drops.
- **A renderer** (`phrenderer`): the tree back to text, 88 columns wide, with nph's rules.
- **A check** (`astcmp`): the input and the output are both parsed with the *unchanged* Nim
  compiler parser, and the two trees must be the same. If they are not, nph refuses to write.

The check is why the button can be trusted on a phone where you cannot easily review a diff: a
formatting bug can produce ugly code, but not different code.
"""

# ============================================================================================
nbChapter("js", "nph in the browser")

nbText: """
The rest of the app is Nimony compiled to WebAssembly. nph is Nim 2 code that imports the Nim 2
compiler, so it needs Nim 2's backends: C (and then a WebAssembly C toolchain with a libc) or
JavaScript. JavaScript needs nothing more than Nim itself and gives one file the page can load,
so that is the route taken: a small entry point, `nphFormatImpl(code)`, compiled with `nim js`.

The JS backend has no files, no terminal, and no raw memory. The compiler's parser is written for
a native binary, so `nim js` stops at each place that uses one of those. What had to change:
"""

nbTable toTableData(@[
  (where: "messages", what: "`stdout`, `stderr`, `std/terminal`", fix: "stand-ins that drop the text; errors are collected through the parser's `writelnHook` instead"),
  (where: "paths and options", what: "`fileExists`, `createDir`, `getAppDir`, ...", fix: "about 20 procs that look for files or the Nim install now do nothing in JS (`when defined(js)`)"),
  (where: "the lexer's buffer", what: "a `cstring` window into memory, refilled with `copyMem`", fix: "in JS the buffer is the whole input as one string, ended by the end-of-file mark"),
  (where: "identifiers", what: "compared as C strings, reading one past the end for `\\0`", fix: "compared as Nim strings, with a past-the-end read giving `\\0`"),
  (where: "comments", what: "kept in a table keyed by the node's address", fix: "JS has no addresses: each node gets a numeric id the first time it is asked for one"),
]):
  tabHeader "What the JS backend needed"
  colsLabel:
    where: "where"
    what: "native code uses"
    fix: "in the browser"
  fmtMarkdown ["what", "fix"]

nbText: &"""
The comment table compiled but did not run: in JS, "the address of a node" is the node object
itself, and hashing it as an integer threw on the first comment. The changes are in
[`tools/nph/js.patch`]({tools}) (most of its 1400 lines are re-indentation); nph's own tests pass
with the JS build, with the same output as the native one.
"""

nbNote(nkAside, """
Size: the JS file is 1.6 MB, 215 KB gzipped, and loads only when *Format* is first tapped. The
artifact host refuses `.gz` files, so like the app's other assets it ships as base64 text and is
unzipped in the page.
""")

# ============================================================================================
nbChapter("nimony", "Teaching nph some Nimony")

nbText: &"""
Nimony's syntax is Nim's with a few additions, so most Nimony code formats as it is. To find the
exceptions, the JS build formatted every `.nim` file in [nim-lang/nimony]({nimony})'s `lib/` and
`tests/nimony/` (1880 files, commit `51aa83ad`, the one the app ships). 49 failed, all on three
constructs:

- **Sum types**: an object `case` with no discriminator field, followed directly by its `of`
  branches. The Nim 2.2 compiler's parser already accepts it; nph's older copy of the parser did
  not, so the compiler's code went into `phparser`.
- **Concept inheritance**: `concept of A, B`, with no parameter list before `of` (and possibly no
  body), as in `Keyable* = concept of Hashable` in Nimony's `std/tables`. Neither parser read it;
  the fix lets `of` come first, and both parsers got it so that the safety check works too. The
  renderer printed only the first parent; now it prints all of them.
- **Typed tuple unpacking**: `let (lo, hi): (int, int) = ...`. The compiler's parser reads it; nph
  read the type and then dropped it, so its own check stopped it. Now it keeps and prints it,
  nested tuples included.
"""

nbFormat "nimony"

nbText: &"""
These are in [`tools/nph/nimony.patch`]({tools}), 134 lines, written against nph's own sources so
they could go back to nph upstream as they are.
"""

# ============================================================================================
nbChapter("numbers", "How well it does")

nbTable toTableData(@[
  (files: "nph's own tests (tests/before)", n: 10, ok: "10 match tests/after", left: "-"),
  (files: "nph's sources (already nph-formatted)", n: 12, ok: "12 unchanged", left: "-"),
  (files: "Nimony lib/ and tests/nimony, before the patch", n: 1880, ok: "1831", left: "49 parse errors"),
  (files: "the same, after", n: 1880, ok: "1878", left: "a source-code filter (`#? stdtmpl`), a test meant not to parse"),
  (files: "this repo's Nim and Nimony files", n: 35, ok: "34", left: "`broken.nim` above, on purpose"),
]):
  tabHeader "Formatting with the JS build"
  colsLabel:
    files: "files"
    n: "count"
    ok: "formatted"
    left: "not formatted"
  fmtMarkdown ["files", "left"]

nbText: """
Formatting twice should change nothing the second time. In two of the Nimony files it does, and
in both the result is still the same tree: a blank line before a comment that the second pass
drops, and a one-line `(echo "area"; 1)` that the second pass spreads over four lines. Both are
in nph itself, not in the port.

Speed: in the browser, loading the formatter takes a moment once; a 20-line solution then takes
about 30 ms, and the app's own 1463-line `app.nim` about 1.4 s (it is parsed three times: once
to format, twice for the check).
"""

# ============================================================================================
nbChapter("build", "Rebuilding it")

nbText: &"""
Everything is in [`tools/nph/`]({tools}). With Nim 2.2.4 (the patches are against its compiler
sources), from the repository root:
"""

nbSource """
nim r tools/nph/build.nim     # clones nph at the pinned commit into wbuild/, patches, nim js,
                              # writes app/assets/nph.js.gz
node tools/nph/test.mjs wbuild/nph-src examples std   # nph's tests, then any .nim files given
"""

nbText: """
`tools/build.nim` then ships `nph.js.gz` with the other assets, as `assets/nph.js.gz.b64.txt`.
`tools/nph/fmt.mjs` formats stdin the same way the button does; this page uses it for the samples.
"""

# ============================================================================================
nbChapter("sources", "Sources")

nbText: &"""
- [arnetheduck/nph]({nphRepo}) at [`2cacf6cc`]({nphAt}) (v0.7.0), and its
  [documentation](https://arnetheduck.github.io/nph/).
- The Nim 2.2.4 compiler sources (`compiler/` of the Nim install).
- [nim-lang/nimony]({nimony}) at `51aa83ad`, for the Nimony files.
- The port: [aoc-nimony tools/nph]({tools}); the samples above are in `blog/snippets/nph_format/`.
"""

nbSave
