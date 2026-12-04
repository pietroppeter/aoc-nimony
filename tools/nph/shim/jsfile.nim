## Stand-ins for stdout/stderr/stdin so the Nim compiler's message code compiles on the JS backend.
## Output written to them is discarded (the browser entry point collects errors through writelnHook).
type
  JsOut* = ref object
var stdout*, stderr*, stdin*: JsOut = JsOut()
proc write*(f: JsOut, s: varargs[string, `$`]) = discard
proc writeLine*(f: JsOut, s: varargs[string, `$`]) = discard
proc flushFile*(f: JsOut) = discard
proc readAll*(f: JsOut): string = ""
