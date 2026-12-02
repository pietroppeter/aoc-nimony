## The devlog's front page: every post in blog/posts/, newest first. Writes dist/blog/index.html.
import std/[os, algorithm]
import nimib
import lib/post

nbInit
nb.doc.filename = nb.outDir / "index.html"
nb.title = "aoc-nimony devlog"
nb.useBlogStyle
nbReview(tpage = "aoc-nimony/blog", tsource = "blog/index.nim")

nbText: """
# aoc-nimony devlog
"""
nbLede: """
Notes from building [a phone app](../index.html) to solve Advent of Code in
[Nimony](https://github.com/nim-lang/nimony), the compiler that becomes Nim 3: deep dives on the
app, learning Nimony and its standard library, and the puzzles themselves. Every Nimony sample in
these posts was compiled and run by the app.
"""

var posts: seq[PostMeta]
for f in walkFiles(nb.doc.thisFile.string.parentDir / "posts" / "*.nim"):
  posts.add postMeta(f)
posts.sort(proc (a, b: PostMeta): int = cmp(b.file, a.file))   # newest first: files start with the date
nbPosts posts

nbText: """
Sources: [blog/ in pietroppeter/aoc-nimony](https://github.com/pietroppeter/aoc-nimony/tree/main/blog).
Made with [nimib](https://github.com/pietroppeter/nimib).
"""
nbSave
