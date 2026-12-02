## Builds the devlog into dist/blog/: every post in posts/, then the index.
## Run from the repo root: `sh blog/deps.sh && nim r blog/build.nim` (Nim 2: nimib does not run
## on Nimony yet). Nimony samples are run separately, by the app: `node tools/snippets.mjs`.
import std/[os, osproc, strutils]

let blog = currentSourcePath().parentDir
var pages: seq[string]
for f in walkFiles(blog / "posts" / "*.nim"): pages.add f
pages.add blog / "index.nim"
for p in pages:
  echo "building ", p.relativePath(blog)
  let (outp, code) = execCmdEx("nim r --hints:off --warnings:off " & quoteShell(p))
  if code != 0:
    quit outp, code
  for line in outp.splitLines:
    if "[nimib]" in line and "saved" in line: echo "  ", line.strip
