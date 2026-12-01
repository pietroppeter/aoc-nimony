# stdindex.nim STDCACHE OUT.json PRELUDE_NIMCACHE: the std index the in-browser driver needs,
# {"modules": {suffix: {"path", "deps": [suffix]}}, "paths": {path: suffix}}.
import std/[syncio, strutils, cmdline, paths, dirs, tables, algorithm]

proc norm(p: string): string =
  ## "../../nimony/lib/std/x.nim" -> "/nimony/lib/std/x.nim"
  var s = p.replace("../", "")
  var i = 0
  while i < s.len and s[i] in {'.', '/'}: inc i
  result = "/" & s.substr(i)
  while result.contains("/./"): result = result.replace("/./", "/")
  while result.contains("//"): result = result.replace("//", "/")

proc filesEnding(dir, suffix: string): seq[string] {.raises.} =
  result = @[]
  for e in walkDir(path(dir)):
    if ($e.path).endsWith(suffix): result.add $e.path

proc kvPairs(s: string; into: var Table[string, string]) =
  ## every `(kv SUFFIX "PATH")` in `s`
  var parts = s.split("(kv ")
  for k in 1 ..< parts.len:
    let q = parts[k]
    let sp = q.find(' ')
    if sp <= 0 or sp + 1 >= q.len or q[sp + 1] != '"': continue
    let rest = q.substr(sp + 2)
    let e = rest.find('"')
    if e < 0: continue
    into[norm(rest.substr(0, e - 1))] = q.substr(0, sp - 1)

proc jsonStr(s: string): string = "\"" & s & "\""

proc main() {.raises.} =
  let args = commandLineParams()
  let std = args[0]
  var path2suf = initTable[string, string]()
  for dir in [std, args[2]]:
    for f in filesEnding(dir, ".s.nif"):
      var head = readFile(f)
      if head.len > 200000: head.setLen 200000
      kvPairs(head, path2suf)
  var suf2path = initTable[string, string]()
  for p, s in pairs(path2suf): suf2path[s] = p
  var mods: seq[string] = @[]
  for f in filesEnding(std, ".s.deps.nif"):
    let suf = ($lastPathPart(path(f))).split('.')[0]
    let s = readFile(f)
    var deps: seq[string] = @[]
    let parts = s.split("(import", 1)
    if parts.len == 2:
      for q in parts[1].split(")", 1)[0].split('"'):
        if q.endsWith(".nim"):
          let d = path2suf.getOrDefault(norm(q))
          if d.len > 0: deps.add jsonStr(d)
    let p = suf2path.getOrDefault(suf)
    mods.add jsonStr(suf) & ": {\"path\": " & (if p.len > 0: jsonStr(p) else: "null") &
      ", \"deps\": [" & deps.join(", ") & "]}"
  sort mods
  var paths: seq[string] = @[]
  for p, s in pairs(path2suf): paths.add jsonStr(p) & ": " & jsonStr(s)
  sort paths
  writeFile(args[1], "{\"modules\": {\n" & mods.join(",\n") & "},\n\"paths\": {\n" & paths.join(",\n") & "}}\n")
  echo mods.len, " modules"

try:
  main()
except:
  quit 1
