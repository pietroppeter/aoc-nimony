# Dependencies from deps.sh (BLOG_DEPS, default ./deps) and the review mode
# (REVIEW_DIR, default ../../claude-artifacts/shared/review, as for tools/build.nim).
import std/os
let deps = getEnv("BLOG_DEPS", thisDir() / "deps")
for d in ["tabelline", "nanuq", "nimib", "fusion", "markdown", "parsetoml", "jsony"]:
  switch("path", deps / d / "src")
switch("path", getEnv("REVIEW_DIR", thisDir() / ".." / ".." / "claude-artifacts" / "shared" / "review"))
switch("path", thisDir())
switch("hints", "off")
