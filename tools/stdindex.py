# Build the std index the in-browser driver needs: suffix -> {path, deps[suffix]}
import re, sys, json, os, glob
S = sys.argv[1]; out = sys.argv[2]
path2suf = {}
for f in glob.glob(S + "/*.s.nif") + glob.glob(sys.argv[3] + "/*.s.nif"):
    head = open(f, errors="replace").read(200000)
    for suf, p in re.findall(r'\(kv (\w+) "([^"]+)"\)', head):
        path2suf[os.path.normpath("/" + p.lstrip("./").replace("../", ""))] = suf
# deps per std module
mods = {}
for f in glob.glob(S + "/*.s.deps.nif"):
    suf = os.path.basename(f).split(".")[0]
    s = open(f).read()
    imps = re.findall(r'"([^"]+\.nim)"', s.split("(import", 1)[1].split(")", 1)[0]) if "(import" in s else []
    mods[suf] = [path2suf.get(os.path.normpath(p)) for p in imps]
suf2path = {v: k for k, v in path2suf.items()}
res = {s: {"path": suf2path.get(s), "deps": [d for d in deps if d]} for s, deps in mods.items()}
json.dump({"modules": res, "paths": path2suf}, open(out, "w"), indent=0)
print(len(res), "modules", sum(1 for r in res.values() if not r["path"]), "without path")
