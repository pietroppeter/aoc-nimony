## nph (github.com/arnetheduck/nph), the Nim formatter, as a JS function for the app.
## `nphFormatImpl(code)` returns "O" & formatted code, or "E" & the error messages.
## Like the nph command, it formats only when the formatted code parses (with the Nim
## compiler's own parser) to the same tree as the input; otherwise it gives an error.
## Built by tools/nph/build.nim (Nim 2, since nph is Nim 2 code).
import std/strutils
import nph/[astcmp, phoptions, phparser, phrenderer]
import nimc/idents

proc nphFormatImpl(input: cstring): cstring {.exportc.} =
  let src = $input
  let conf = newConfigRef()
  conf.errorMax = int.high
  var msgs = ""
  conf.writelnHook = proc(s: string) = msgs.add s & "\n"
  let node = parseString(src, newIdentCache(), conf, "code.nim")
  if conf.errorCounter > 0:
    return cstring("E" & msgs)
  var output = renderTree(node, conf)
  if not output.endsWith("\n"): output.add "\n"
  if conf.errorCounter > 0:
    return cstring("E" & msgs)
  case equivalent(src, "code.nim", output, "formatted.nim").kind
  of Same: result = cstring("O" & output)
  of ParseError: result = cstring("Ethe Nim parser cannot read this code\n" & msgs)
  of Different: result = cstring("Eformatting would change the code's meaning (an nph bug), so it was left as is\n" & msgs)
