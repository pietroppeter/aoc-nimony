# build.py: app.nim -> app.js (Nimony), then dist/ with index.html (+ review mode, report)
import os, re, json, shutil, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
A = ROOT + "/app"; D = ROOT + "/dist"
# review mode comes from github.com/pietroppeter/claude-artifacts (shared/review)
R = os.environ.get("REVIEW_DIR", ROOT + "/../claude-artifacts/shared/review")
NIMONY = os.environ.get("NIMONY", "/nimony")  # patched nimony checkout, bin/nimony built
env = dict(os.environ, XDG_CACHE_HOME=os.environ.get("XDG_CACHE_HOME", "/sc"))
r = subprocess.run([NIMONY + "/bin/nimony", "j", "--browser", "--out:app.js", "app.nim"], cwd=A, env=env, capture_output=True, text=True)
if r.returncode: print(r.stdout[-3000:], r.stderr[-3000:]); sys.exit(1)
os.makedirs(D + "/assets", exist_ok=True)
for f in ["app.js", "worker.js", "kernel.js", "driver.js", "pack.js"]: shutil.copy(A + "/" + f, D + "/" + f)
import base64
for f in os.listdir(D + "/assets"): os.remove(D + "/assets/" + f)
for f in os.listdir(A + "/assets"):
    if f.endswith(".gz"):  # the artifact host serves no .gz: ship gzip bytes as base64 text
        open(D + "/assets/" + f + ".b64.txt", "wb").write(base64.b64encode(open(A + "/assets/" + f, "rb").read()))
    else: shutil.copy(A + "/assets/" + f, D + "/assets/" + f)
sizes = {f: os.path.getsize(D + "/assets/" + f) for f in os.listdir(D + "/assets") if f.endswith(".b64.txt")}
nim = open(R + "/review.nim").read()
a = nim.index('const reviewRules = """') + len('const reviewRules = """'); css = nim[a:nim.index('"""', a)]
js = open(R + "/assets/review.js").read()
html = open(A + "/index.src.html").read()
report = open(A + "/report.html").read()
html = html.replace("/*REVIEW_CSS*/", css).replace("/*SIZES*/", "const SIZES = " + json.dumps(sizes) + ";")
html = html.replace("<!--REPORT-->", report)
html = html.replace("<!--REVIEW_JS-->", "<script>\ndocument.addEventListener('DOMContentLoaded', function () {\n" + js + "});\n</script>")
open(D + "/index.html", "w").write(html)
print("ok", os.path.getsize(D + "/index.html"), "bytes index,", os.path.getsize(D + "/app.js"), "bytes app.js")
