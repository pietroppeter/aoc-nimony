## JS stand-in for std/terminal: the few names nph and the Nim compiler use, without effect.
import std/macros
import jsfile
type
  Style* = enum
    styleBright = 1, styleDim, styleItalic, styleUnderscore, styleBlink, styleBlinkRapid, styleReverse, styleHidden, styleStrikethrough
  ForegroundColor* = enum
    fgBlack = 30, fgRed, fgGreen, fgYellow, fgBlue, fgMagenta, fgCyan, fgWhite, fg8Bit, fgDefault
  BackgroundColor* = enum
    bgBlack = 40, bgRed, bgGreen, bgYellow, bgBlue, bgMagenta, bgCyan, bgWhite, bg8Bit, bgDefault
  TerminalCmd* = enum
    resetStyle, fgColor, bgColor
proc isatty*(f: JsOut): bool = false
proc resetAttributes*(f: JsOut) = discard
macro styledWriteLine*(f: JsOut, m: varargs[typed]): untyped = newEmptyNode()
macro styledWrite*(f: JsOut, m: varargs[typed]): untyped = newEmptyNode()
