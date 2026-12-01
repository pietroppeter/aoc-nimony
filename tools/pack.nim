# pack.nim OUT.pack.gz FILE...: files (absolute paths) into one gzip'd pack for the browser.
# Format: "NPK1", u32le(len(json)), json [[path, size], ...], then the file bytes in order.
import std/[syncio, cmdline]
import std/compress/gzip

proc jsonStr(s: string): string =
  result = "\""
  for c in s:
    if c == '"' or c == '\\': result.add '\\'
    result.add c
  result.add '"'

proc main() {.raises.} =
  let args = commandLineParams()
  var head = "["
  var data = ""
  for i in 1 ..< args.len:
    let blob = readFile(args[i])
    if i > 1: head.add ", "
    head.add "[" & jsonStr(args[i]) & ", " & $blob.len & "]"
    data.add blob
  head.add "]"
  var all = "NPK1"
  var n = head.len
  for k in 0 ..< 4:
    all.add char(n and 0xff)
    n = n shr 8
  all.add head
  all.add data
  writeFile(args[0], compress(all, fmtGzip, 9))
  echo args[0], " ", args.len - 1, " files ", all.len, " bytes"

try:
  main()
except:
  quit 1
