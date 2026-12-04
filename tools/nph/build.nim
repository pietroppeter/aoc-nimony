## Builds app/assets/nph.js.gz: the nph formatter compiled to JS with Nim 2.
## Run from the repo root: nim r tools/nph/build.nim
## Env: NPH (an nph checkout at NphCommit; cloned into wbuild/ when unset),
##      NIM_COMPILER (Nim 2.2.4's compiler/ folder; default: the one next to `nim`).
##
## Steps: copy nph's src/ and the Nim compiler sources into wbuild/nphjs, point nph at
## that compiler copy, apply nimony.patch (Nimony syntax: sum-type `case`, `concept of A, B`,
## typed tuple unpacking) and js.patch (what the JS backend lacks: files, raw memory,
## pointers as ids), then `nim js` tools/nph/nphjs.nim and gzip it.
import std/[os, osproc, strutils]

const
  NphRepo = "https://github.com/arnetheduck/nph"
  NphCommit = "2cacf6cc28116e4046e0b67a13545af5c4e756bd" # v0.7.0 + changelog edits
  NimWanted = "2.2.4"

proc run(cmd: string) =
  echo "$ ", cmd
  if execShellCmd(cmd) != 0: quit "failed: " & cmd

proc main() =
  let root = getCurrentDir()
  let here = root / "tools/nph"
  let wb = root / "wbuild"
  let (ver, _) = execCmdEx("nim --version")
  if NimWanted notin ver.splitLines()[0]:
    quit "needs Nim " & NimWanted & " (the patches are against its compiler sources), got: " & ver.splitLines()[0]
  var nph = getEnv("NPH")
  if nph.len == 0:
    nph = wb / "nph-src"
    if not dirExists(nph):
      run "git clone -q " & NphRepo & " " & quoteShell(nph)
    run "git -C " & quoteShell(nph) & " checkout -q " & NphCommit
  var compiler = getEnv("NIM_COMPILER")
  if compiler.len == 0:
    var exe = findExe("nim")
    if symlinkExists(exe): exe = expandSymlink(exe)
    compiler = exe.parentDir.parentDir / "compiler"
  let work = wb / "nphjs"
  removeDir(work)
  createDir(work)
  copyDir(nph / "src", work / "nph")
  copyDir(compiler, work / "nimc")
  for f in walkFiles(work / "nph/*.nim"):
    writeFile(f, readFile(f).replace("\"$nim\"/compiler", "\"../nimc\""))
  for p in ["nimony.patch", "js.patch"]:
    run "cd " & quoteShell(work) & " && patch -s -p1 < " & quoteShell(here / p)
  copyDir(here / "shim", work / "shim")
  copyFile(here / "nphjs.nim", work / "nphjs.nim")
  copyFile(here / "nim.cfg", work / "nim.cfg")
  run "cd " & quoteShell(work) & " && nim js --hints:off -d:release -o:nph.js nphjs.nim"
  run "gzip -9n < " & quoteShell(work / "nph.js") & " > " & quoteShell(root / "app/assets/nph.js.gz")
  echo "ok app/assets/nph.js.gz, ", getFileSize(root / "app/assets/nph.js.gz"), " bytes"

main()
