## title: Nimony's std/tables, and the CountTable that forgets after sorting
## summary: Where Nimony's `std/tables` came from (24 commits since Jan 2025), how it differs from Nim 2's, what the new `CountEntry` is, and why `isSorted` guards less than it seems.
## tags: nimony, stdlib, tables
## date: 2026-12-02
import std/strformat
import nimib
import tabelline, tabelline/nimib
import lib/post

nbInit
nbPost

const
  repo = "https://github.com/nim-lang/nimony"
  c = repo & "/commit/"
  pr = repo & "/pull/"
  src = repo & "/blob/0cc8cece/lib/std/tables.nim"
  nim2src = "https://github.com/nim-lang/Nim/blob/v2.2.4/lib/pure/collections/tables.nim"

nbLede: """
Solving puzzles in the app I kept reaching for `std/tables`, and reading its source I got curious:
when did it arrive in Nimony, how did it change, and how is it different from the Nim 2 module I
know? Counting things is half of Advent of Code, so this post looks hardest at `CountTable`: its
new `CountEntry` and its `isSorted` field, which turns out to do less than it seems.
"""

nbTldr: """
- **History.** `std/tables` came to Nimony on 30 Jan 2025 as 132 lines with one type, `Table`.
  It grew slowly (contracts, concepts, out-of-memory rules) until 17 Nov 2026, when a port of
  Nim's API added `OrderedTable` for real and `CountTable` (+578 lines). It is 881 lines today.
- **`Table` is a different data structure.** Nim 2 keeps one open-addressing array. Nimony keeps
  the pairs in a dense `seq`, in insertion order, plus a separate hash index, which tiny tables
  (four pairs or fewer) do not even build.
- **`CountTable` is a close port** of Nim 2's: same slots, same probing, same API. `CountEntry`
  is not a new concept, just a (private) name for the `tuple[key: K, val: int]` that Nim 2 spells
  out every time.
- **`isSorted` is a guard, and a partial one.** `sort` turns the hash table into a sorted list in
  place; the flag only makes five procs assert. `getOrDefault`, `del`, `pop` and `==` keep going
  and quietly give wrong answers, in Nimony and in Nim 2. Nothing uses the flag to be faster.
"""

nbToc @[
  ("history", "When it arrived, and how it changed"),
  ("table", "`Table`: not the Nim 2 data structure"),
  ("counttable", "`CountTable`: a close port"),
  ("countentry", "`CountEntry`: a name for a tuple"),
  ("sorted", "`isSorted`: the table forgets after sorting"),
  ("aoc", "What to do in a puzzle"),
  ("sources", "Sources"),
]

nbNote(nkAside, &"""
The Nimony samples below were compiled and run by the app itself (its Nimony tools, compiled to
WebAssembly, in a headless browser), with the standard library it ships: nimony at
[`51aa83ad`]({c}51aa83ad) (29 Nov 2026). The Nim 2 samples ran with Nim 2.2.4 when this page was
built. The source quoted is `lib/std/tables.nim` at [`0cc8cece`]({src}).
""")

# ============================================================================================
nbChapter("history", "When it arrived, and how it changed")

nbText: &"""
`git log --follow lib/std/tables.nim` in [nim-lang/nimony]({repo}) gives 24 commits. The first
is from 30 Jan 2025, three weeks before Nimony's first "hello world": Andreas Rumpf's
[#429 "added stdlib collections"]({pr}429). Most of the rest are the module keeping up with the
language around it, until November 2026, when it caught up with Nim's API in one go.
"""

nbEvents @[
  (date: "30 Jan 2025", url: c & "2da4747d", big: true, text: """
**Born**, in [#429](""" & pr & """429), "added stdlib collections": 132 lines, one type,
`Table[K, V]`, with `data: seq[(K, V)]` and a separate index `hashes: seq[HashEntry]`. Already
the dense layout of the next chapter."""),
  (date: "Mar 2025", url: c & "34ef592b", big: false, text: """
Tomohiro makes it compile ([#742](""" & pr & """742)), changes how `1.5 * n` is computed to avoid
overflow ([#818](""" & pr & """818)), and makes `pairs` yield `(lent K, lent V)` and adds
`mpairs` ([#819](""" & pr & """819)). metagn moves `assert` to `std/assertions` ([#899](""" & pr & """899))."""),
  (date: "19 Aug 2025", url: c & "97736b8f", big: false, text: """
ringabout: `[]` gets `.raises` (a missing key raises `KeyError`, which Nimony checks), and
`getOrQuit` is added for code that would rather stop ([#1409](""" & pr & """1409))."""),
  (date: "Mar to May 2026", url: c & "46441882", big: false, text: """
Bootstrapping: `func` versus `proc` made strict ([#1715](""" & pr & """1715)), and while making
Nimony compile itself, `keys`, `values`, `mvalues`, `del` and `OrderedTable` appear
([#1808](""" & pr & """1808), "Tier 6"). `OrderedTable` is a plain alias of `Table`: "Nimony's
`Table` is already insertion-ordered"."""),
  (date: "Sep 2026", url: c & "13ee81f3", big: false, text: """
Concepts: `Keyable` (keys need `hash` and `==`, there since Mar 2025) becomes `concept of
Hashable`, and `Table[string, int]` stops needing `import std/hashes` ([#2556](""" & pr & """2556)). Static contracts
(`requires`/`ensures`, [#2517](""" & pr & """2517)) prove the index arithmetic. `new` panics on
out-of-memory ([#2581](""" & pr & """2581)); the table learns to refuse an insert instead of corrupting itself."""),
  (date: "17 Nov 2026", url: c & "b42a1c2f", big: true, text: """
**The port.** Amjad Ben Hedhili's "tables: port the stdlib table API" ([#2979](""" & pr & """2979)):
+578 lines. `OrderedTable` becomes a wrapper object, `CountTable` arrives (with `CountEntry` and
`isSorted`), plus `pop`, `take`, `toTable`, `sort`, `merge`, `smallest`, `largest`. "The ref table
variants are intentionally not carried over." """),
  (date: "17 Nov 2026", url: c & "89ba16cd", big: false, text: """
Same day, Araq, while profiling Shoggoth ([#3039](""" & pr & """3039)): `hash(int)` is the
identity, so dense keys made long probe runs; `probeStart` now scrambles where `Table`'s probe
starts. A lookup had cost ~1500 instructions."""),
  (date: "22 to 23 Nov 2026", url: c & "36bde262", big: false, text: """
`CountTable` slots are emptied with a new `clearEntry` instead of `default(CountEntry[K])`
(avoidtemps, [#3089](""" & pr & """3089)); then `move` starts resetting to `default(T)`, so
`inc`, `del`, `pop`, `merge` and `toCountTable` need `K: HasDefault`, and `clearEntry` calls
`=destroy` and `=wasMoved` itself ([#3120](""" & pr & """3120))."""),
  (date: "29 Nov 2026", url: c & "0cc8cece", big: true, text: """
`Table.del` becomes an O(1) swap-remove ([#3259](""" & pr & """3259), fixing #2798): the last pair
moves into the hole, like `seq.del`. Deleting and re-adding a key among 10 000 went from 83 928 ns
to 69 ns. `OrderedTable` keeps the old order-preserving delete. (The app's std is from just before this.)"""),
]

nbText: "The size of the file after each commit that changed more than a few lines:"

nbTable toTableData(@[
  (date: "30 Jan 2025", commit: "2da4747d", lines: 132, who: "Andreas Rumpf", what: "born: `Table` only"),
  (date: "11 Mar 2025", commit: "34ef592b", lines: 136, who: "Tomohiro", what: "compiles, first test"),
  (date: "19 Aug 2025", commit: "97736b8f", lines: 147, who: "ringabout", what: "`.raises` on `[]`, `getOrQuit`"),
  (date: "23 Apr 2026", commit: "46441882", lines: 185, who: "Andreas Rumpf", what: "`keys`, `del`, `OrderedTable` alias"),
  (date: "15 Sep 2026", commit: "b14838ca", lines: 240, who: "Andreas Rumpf", what: "static contracts"),
  (date: "27 Sep 2026", commit: "adae2c38", lines: 275, who: "Andreas Rumpf", what: "out-of-memory refusal"),
  (date: "17 Nov 2026", commit: "b42a1c2f", lines: 804, who: "Amjad Ben Hedhili", what: "the port: `OrderedTable`, `CountTable`"),
  (date: "17 Nov 2026", commit: "89ba16cd", lines: 817, who: "Andreas Rumpf", what: "`probeStart`"),
  (date: "23 Nov 2026", commit: "3bc272c2", lines: 826, who: "Andreas Rumpf", what: "`HasDefault`, `clearEntry`"),
  (date: "29 Nov 2026", commit: "0cc8cece", lines: 881, who: "Andreas Rumpf", what: "swap-remove `del`"),
]):
  tabHeader "lib/std/tables.nim over time"
  colsLabel:
    date: "date"
    commit: "commit"
    lines: "lines"
    who: "by"
    what: "what"
  fmtMarkdown ["what"]

# ============================================================================================
nbChapter("table", "`Table`: not the Nim 2 data structure")

nbText: &"""
Nim 2's [`Table`]({nim2src}) is one open-addressing array of `(hcode, key, val)` slots; iteration
walks the slots, so the order looks random. Nimony's `Table` is laid out like Python's dict since
3.6: the pairs live in a dense `seq`, in the order they came, and a second array of
`HashEntry(fullhash, position)` points into it.

"""

nbSource """
type
  HashEntry = object
    fullhash: Hash
    position: int # index into `data`; 1 based so that 0 means "unfilled"
  Table*[K, V] = object
    data: seq[(K, V)]
    hashes: seq[HashEntry]
"""

nbText: &"""

Three things follow. Iteration is a walk over `data`, so it comes out in insertion order. A table
of up to four pairs (`HashThreshold`) builds no index at all and finds keys by comparing them one
by one, without hashing. And the index can be dropped and rebuilt from `data` at any time, which
is how the module survives a failed allocation: it scans instead of trusting a half-built index.
"""

nbNimony "order"
nbNim2 "order"

nbNote(nkCareful, """
Insertion order is a property of the layout, not a promise. Since 29 Nov 2026 `Table.del` moves
the last pair into the deleted one's place, so after a `del` the order is no longer the order of
insertion. Use `OrderedTable` when the order matters: it keeps the old shifting delete.
""")

nbText: """
The rest of the differences are about the language Nimony is:

- **No `ref` variants.** `TableRef`, `OrderedTableRef`, `CountTableRef` and their `new...`
  constructors are gone on purpose: the value tables are mutated through `var` parameters.
- **Keys are a concept.** `Table[K: Keyable, V]`, where `Keyable` is `Hashable` plus `==`. A key
  type that cannot be hashed fails at the call, with a concept mismatch, not deep in an instantiation.
- **Errors are checked.** `t[k]` raises `KeyError` through Nimony's `.raises`, so the caller has to
  handle or propagate it; `getOrQuit` is the version that stops the program instead.
- **Contracts.** `{.requires.}`, `{.ensures.}` and `{.assume.}` annotations let the compiler prove
  the index arithmetic in range at compile time.
- **Out of memory is survivable.** An insert that cannot allocate is refused and the table stays
  consistent (the comments in the source explain each case at length).
"""

nbText: "Comparing the exported names of the two modules:"

nbTable toTableData(@[
  (name: "`add`, `allValues`, `withValue`, `indexBy`", nim2: "yes", nimony: "no", note: "`add` (duplicate keys) was already deprecated in Nim 2"),
  (name: "`newTable`, `newOrderedTable`, `newCountTable`, `newTableFrom`", nim2: "yes", nimony: "no", note: "no ref variants"),
  (name: "`hash` of a table", nim2: "yes", nimony: "no", note: "tables cannot be keys"),
  (name: "`getOrQuit`", nim2: "no", nimony: "yes", note: "`[]` that stops instead of raising"),
  (name: "the other 30: `[]`, `[]=`, `pop`, `take`, `sort`, `merge`, iterators...", nim2: "yes", nimony: "yes", note: "same names, Nimony constraints"),
]):
  tabHeader "Exported routines of std/tables"
  colsLabel:
    name: "routines"
    nim2: "Nim 2"
    nimony: "Nimony"
    note: "note"
  fmtMarkdown ["name", "note"]

# ============================================================================================
nbChapter("counttable", "`CountTable`: a close port")

nbText: &"""
`CountTable` did not get the new layout. It is Nim 2's, translated: one array of `(key, val)`
slots, a slot is empty when its count is 0 (so no hash is stored), linear probing, and deletion by
backward shift so that no tombstones pile up. The API is the same too:
"""

nbNimony "counting"

nbText: """
The differences are small and all come from the language:

- `K: Keyable and HasDefault` on everything that may `move` a key (since 23 Nov 2026).
- `genHash` replaces a zero hash with 314159265, and the probing helpers carry contracts.
- `echo c` does not compile: Nimony's `echo` does not call `$` for you on a type like
  `CountTable`, so it is `echo $c`. (The same goes for tuples, which have no `$` at all.)
- No `CountTableRef`.
"""

# ============================================================================================
nbChapter("countentry", "`CountEntry`: a name for a tuple")

nbText: &"""
This is the part of the source that looks new:

"""

nbSource """
type
  CountEntry[K] = tuple[key: K, val: int]
  CountEntrySeq[K] = seq[CountEntry[K]]
  CountTable*[K] = object ## Hash table that counts the occurrences of keys.
    data: CountEntrySeq[K]
    counter: int
    isSorted: bool
"""

nbText: &"""

In [Nim 2]({nim2src}) the same thing has no name: the field is
`data: seq[tuple[key: A, val: int]]`, and `smallest`, `largest`, `ctRawInsert` and `ctCmp` all
spell out `tuple[key: A, val: int]` again. The port gave it a name, and later commits used it:
`newSeq[CountEntry[K]](n)` to grow, `clearEntry(e: var CountEntry[K])` to empty a slot, and the
comparison that `sort` passes to `algorithm.sort`.

So it is a name, not a new type: a tuple type is structural, and `CountEntry[char]` is the same
type as `tuple[key: char, val: int]`. The name is not exported, though (no `*`), even if
`smallest` and `largest` return it. Your code cannot write it, but it can write the tuple:
"""

nbNimony "entry"
nbNimony "entry_tuple"

nbNote(nkAside, """
Exporting it (`CountEntry*`) would cost nothing and give user code a name for the result of
`smallest`, `largest` and the pairs of a count.
""")

# ============================================================================================
nbChapter("sorted", "`isSorted`: the table forgets after sorting")

nbText: """
`sort` is the one operation that does not fit a hash table. It sorts the slot array itself, in
place, by count:

"""

nbSource """
proc sort*[K](t: var CountTable[K]; order = SortOrder.Descending) =
  ## Sorts by count. Once sorted, the table must not be modified.
  algorithm.sort(t.data, proc (x, y: CountEntry[K]): int = ctCmp(x, y), order)
  t.isSorted = true
"""

nbText: &"""

After that the keys are no longer where their hash says, so the table cannot find them. What is
left is a list in count order, which the iterators walk: that is what `sort` is for. `isSorted`
records that this happened. Nim 2 has the same flag and the same rule, "you must not modify `t`
afterwards".

The flag is read in only five places: `[]`, `[]=`, `inc`, `hasKey` (and so `contains`) and
`merge` (the table merged into) start with
`assert(not t.isSorted, "CountTable must not be used after sorting")`. Nothing else looks at it.
"""

nbNimony "sorted_get"

nbText: """
The other lookups do not assert. They probe the sorted array as if it were still a hash table, and
answer:
"""

nbNimony "sorted"

nbText: """
Read the output line by line. The iteration is in count order, as promised. `getOrDefault('a')`
says 0 for the most common letter. `smallest` and `largest` are right, because they scan every
slot. And `==` is not even symmetric: `c == fresh` walks `c` and looks keys up in `fresh`, which
works; `fresh == c` looks them up in `c`, which cannot find them.

Changing the table is no better. `del` and `pop` do not assert either: they cannot find the key,
so `del` does nothing and `pop` says it was never there.
"""

nbNimony "sorted_del"
nbNimony "sorted_pop"

nbText: """
How many keys get lost depends only on where each key's probe starts, so it changes with the
keys, the size of the table and the hash function. Here is the same check on a few strings, in
Nimony and in Nim 2 (whose `hash` for integers is not the identity):
"""

nbNimony "lost"
nbNim2 "lost"

nbNote(nkNim2, """
Nim 2 checks the same five procs, so the same traps are there. Its `==` asserts on one side,
because it is written with `hasKey`; Nimony reimplemented `==` by probing, without the check.
And with Nim 2's hash, `getOrDefault` and `pop` happen to find `'a'` in `"abracadabra"`, which
makes the bug harder to see.
""")

nbNim2 "sorted"

nbText: """
So the flag guards, partly, and it is never used to do better. A few things it could do:

- **Guard everything.** Assert in `getOrDefault`, `del`, `pop`, `==` and in `merge` for the table
  merged from, like the other five. Then a sorted table fails loudly instead of answering wrongly.
- **Or keep working.** When `isSorted` is set, a lookup could scan the slots: O(n) but correct.
  `largest` and `smallest` could be O(1): the first and last used slot.
- **Or do not destroy.** A `sorted(t): seq[CountEntry[K]]` (or `mostCommon(t, n)`, as Python's
  `Counter` has) would return the counts in order and leave the table a table. That would also be
  a reason to export `CountEntry`.
"""

# ============================================================================================
nbChapter("aoc", "What to do in a puzzle")

nbText: """
Count with a `CountTable`, ask it for `largest` or `smallest` when you need one entry, and when you
need the counts in order, copy them out and sort the copy. The table stays a table:
"""

nbNimony "topn"

nbText: """
Write the tuple type out (or give it your own name): it is the `CountEntry` you cannot name.
"""

# ============================================================================================
nbChapter("sources", "Sources")

nbText: &"""
- [nim-lang/nimony]({repo}), `lib/std/tables.nim` and `git log --follow` on it, at
  [`0cc8cece`]({src}) (29 Nov 2026); the commit messages quoted are those of the linked commits.
- Nim 2.2.4, [`lib/pure/collections/tables.nim`]({nim2src}).
- The samples: [blog/snippets/nimony_tables](https://github.com/pietroppeter/aoc-nimony/tree/main/blog/snippets/2026-12-02-nimony-tables).
"""

nbSave
