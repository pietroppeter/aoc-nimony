# build.nim: app.nim -> app.js (with `nimony j --browser`), then dist/ with index.html
# (review mode, report, asset sizes inlined). Run: nimony c -r tools/build.nim
# Run from the repo root. Env: NIMONY (patched nimony checkout, default /nimony),
#      REVIEW_DIR (claude-artifacts/shared/review, default ../claude-artifacts/shared/review).
import std/[syncio, strutils, envvars, paths, files, osproc, base64]
import std/dirs except getCurrentDir


proc fail(msg: string) {.raises.} =
  echo msg
  raise Failure

proc between(s, a, b: string): string {.raises.} =
  ## the text of `s` after the first `a`, up to the next `b`
  let parts = s.split(a, 1)
  if parts.len < 2: fail("not found: " & a)
  result = parts[1].split(b, 1)[0]

proc main() {.raises.} =
  let root = $getCurrentDir()
  let App = root & "/app"
  let Dist = root & "/dist"
  let nimony = getEnv("NIMONY", "/nimony")
  let review = getEnv("REVIEW_DIR", root & "/../claude-artifacts/shared/review")
  let (outp, code) = execCmdEx("cd " & App & " && " & nimony &
    "/bin/nimony j --browser --out:app.js app.nim")
  if code != 0: fail(outp)
  createDir(path(Dist & "/assets"))
  for f in ["app.js", "worker.js", "kernel.js", "driver.js", "pack.js"]:
    copyFile(path(App & "/" & f), path(Dist & "/" & f))
  for e in walkDir(path(Dist & "/assets")): removeFile(e.path)
  # the artifact host serves no .gz: ship gzip bytes as base64 text
  var sizes = ""
  for e in walkDir(path(App & "/assets")):
    let name = $lastPathPart(e.path)
    if name.endsWith(".gz"):
      let b64 = encode(readFile($e.path))
      writeFile(Dist & "/assets/" & name & ".b64.txt", b64)
      if sizes.len > 0: sizes.add ", "
      sizes.add "\"" & name & ".b64.txt\": " & $b64.len
    else:
      copyFile(e.path, path(Dist & "/assets/" & name))
  let css = between(readFile(review & "/review.nim"), "const reviewRules = \"\"\"", "\"\"\"")
  let js = readFile(review & "/assets/review.js")
  var html = readFile(App & "/index.src.html")
  html = html.replace("/*REVIEW_CSS*/", css)
  html = html.replace("/*SIZES*/", "const SIZES = {" & sizes & "};")
  html = html.replace("<!--REPORT-->", readFile(App & "/report.html"))
  html = html.replace("<!--REVIEW_JS-->", "<script>\ndocument.addEventListener('DOMContentLoaded', function () {\n" &
    js & "});\n</script>")
  writeFile(Dist & "/index.html", html)
  # the editor's UI branches: the same page at ui/<name>/, which loads the app from two
  # folders up (data-root) and starts with that UI (data-ui); same origin, so same saved code
  for (name, ui) in [("lines", "lines"), ("strip", "strip"), ("both", "lines strip")]:
    createDir(path(Dist & "/ui/" & name))
    writeFile(Dist & "/ui/" & name & "/index.html",
      html.replace("<html lang=\"en\">", "<html lang=\"en\" data-ui=\"" & ui & "\" data-root=\"../../\">"))
  echo "ok ", html.len, " bytes index"

try:
  main()
except:
  quit 1
