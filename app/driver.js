// driver.js: the `nimony w` build plan, replayed in the browser. Each step is
// one of Nimony's own tools (compiled to wasm by Nimony) run by kernel.js.
import { runTool } from "./kernel.js";

// `cfg`: { tools: {nifler2, nimsem, shoggoth, jorogumo} as WebAssembly.Module,
//          nimonyDir, stdcache, xdir (stdcache/w-xxx), optionkey, index }
export function compile(cfg, fs, mainPath, log = () => {}) {
  const cwd = mainPath.slice(0, mainPath.lastIndexOf("/")) || "/";
  const name = mainPath.slice(cwd.length + 1).replace(/\.nim$/, "");
  const nc = "nimcache", wd = nc + "/w";
  const timings = [];
  const run = (tool, args) => {
    const t0 = performance.now();
    const r = runTool(cfg.tools[tool], [tool, ...args], fs, { cwd, exe: cfg.nimonyDir + "/bin/" + tool });
    timings.push([tool + (args[0] && args[0].length <= 2 ? " " + args[0] : ""), performance.now() - t0]);
    log(tool, r);
    if (r.code !== 0) throw Object.assign(new Error(tool + " failed"), { tool, result: r, timings });
    return r;
  };
  // stale outputs would be read as inputs: start clean
  for (const k of [...fs.files.keys()]) if (k.startsWith(cwd + "/" + nc + "/")) fs.remove(k);
  run("nifler2", ["--portablePaths", "--deps", "parse", name + ".nim", `${nc}/${name}.p.nif`]);
  run("nimsem", ["--base:.", "--cpu:wasm32", "--os:standalone", "--bits:32", "--define:nimNativeAlloc",
    `--nimcache:${nc}`, `--stdcache:${cfg.stdcache}`, `--optionkey:${cfg.optionkey}`, "m", "--isMain", `${nc}/${name}.p.nif`]);
  // std modules reachable from the program, from its deps and the std index
  const deps = fs.text(`${cwd}/${nc}/${name}.s.deps.nif`);
  const imports = [...(deps.split("(import")[1] || "").split(")")[0].matchAll(/"([^"]+)"/g)].map((m) => m[1]);
  const seen = new Set(); const todo = imports.map((p) => cfg.index.paths[p]).filter(Boolean);
  const unknown = imports.filter((p) => !cfg.index.paths[p]);
  if (unknown.length) throw Object.assign(new Error("not in the precompiled std: " + unknown.join(", ")), { timings });
  while (todo.length) { const s = todo.pop(); if (seen.has(s)) continue; seen.add(s); for (const d of cfg.index.modules[s].deps) todo.push(d); }
  const std = [...seen];
  const B = ["--bits:32", "--cpu:le"];
  run("shoggoth", ["c", ...B, "--os:Standalone", `--stdcache:${cfg.stdcache}`, "--flags:br", "--isMain", "--app:console", `--outdir:${wd}`, `${nc}/${name}.s.nif`]);
  const xs = [`${wd}/${name}.x.nif`, ...std.map((s) => `${cfg.xdir}/${s}.x.nif`)];
  run("shoggoth", ["dl", ...B, `--outdir:${wd}`, ...xs]);
  for (const x of xs) {
    const m = x.slice(x.lastIndexOf("/") + 1).replace(/\.x\.nif$/, "");
    run("shoggoth", ["de", ...B, `--outdir:${wd}`, x, `${wd}/${m}.live.nif`]);
  }
  const cs = [name, ...std].map((m) => `${wd}/${m}.c.nif`);
  run("jorogumo", ["w", "--plat:standalone", "--plat:wasm32", "--host-imports", `-o:${name}.wasm`, ...cs]);
  return { wasm: fs.get(`${cwd}/${name}.wasm`), timings };
}
