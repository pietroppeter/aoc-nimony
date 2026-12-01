// worker.js: the compile worker (loads Nimony's tools + std once) and the
// run worker (runs one user program; the page terminates it to stop a run).
import { MemFS, runTool } from "./kernel.js";
import { compile } from "./driver.js";
import { unpack, gunzip } from "./pack.js";

const STD = "/sc/nimony/stdlib/jwvj291/bin/6c0iy21";
const TOOLS = ["nifler2", "nimsem", "shoggoth", "jorogumo"];
const post = (m, t) => postMessage(m, t || []);

async function fetchBytes(url, label, total, done) {
  const res = await fetch(url);
  if (!res.ok) throw new Error(url + ": HTTP " + res.status);
  const reader = res.body.getReader(); const parts = []; let n = 0;
  for (;;) {
    const { done: end, value } = await reader.read(); if (end) break;
    parts.push(value); n += value.length; done.bytes += value.length;
    post({ type: "progress", label, bytes: done.bytes, total });
  }
  const out = new Uint8Array(n); let o = 0; for (const p of parts) { out.set(p, o); o += p.length; }
  // assets are gzip bytes as base64 text (the artifact host serves no .gz)
  const b64 = new TextDecoder().decode(out);
  return Uint8Array.fromBase64 ? Uint8Array.fromBase64(b64) : Uint8Array.from(atob(b64), (c) => c.charCodeAt(0));
}

let state = null;
async function init(sizes) {
  const total = Object.values(sizes).reduce((a, b) => a + b, 0); const done = { bytes: 0 };
  const fs = new MemFS();
  const t0 = performance.now();
  const [src, cache, index, ...tools] = await Promise.all([
    fetchBytes("assets/src.pack.gz.b64.txt", "std sources", total, done),
    fetchBytes("assets/cache.pack.gz.b64.txt", "precompiled std", total, done),
    fetch("assets/stdindex.json").then((r) => r.json()),
    ...TOOLS.map((t) => fetchBytes("assets/" + t + ".wasm.gz.b64.txt", t, total, done)),
  ]);
  post({ type: "progress", label: "unpacking", bytes: total, total });
  unpack(await gunzip(src), fs); unpack(await gunzip(cache), fs);
  const mods = {};
  for (let i = 0; i < TOOLS.length; i++) mods[TOOLS[i]] = await WebAssembly.compile(await gunzip(tools[i]));
  state = { fs, cfg: { tools: mods, nimonyDir: "/nimony", stdcache: STD, xdir: STD + "/w-imjelf",
    optionkey: "9638C6F89CCE8D2BC955C0C0C5B4FE4826EDC1AA", index } };
  post({ type: "ready", ms: Math.round(performance.now() - t0) });
}

function doCompile(msg) {
  const { fs, cfg } = state;
  for (const k of [...fs.files.keys()]) if (k.startsWith("/w/") && !k.startsWith("/w/nimcache/")) fs.remove(k);
  fs.write("/w/main.nim", msg.code);
  const t0 = performance.now();
  try {
    const r = compile(cfg, fs, "/w/main.nim");
    const wasm = r.wasm.slice();
    post({ type: "compiled", wasm, ms: Math.round(performance.now() - t0), timings: r.timings, id: msg.id }, [wasm.buffer]);
  } catch (e) {
    const r = e.result || {};
    post({ type: "compileError", id: msg.id, tool: e.tool || "", text: ((r.stdout || "") + (r.stderr || "")) || e.message, ms: Math.round(performance.now() - t0) });
  }
}

function doRun(msg) {
  const fs = new MemFS();
  for (const [name, text] of Object.entries(msg.files)) fs.write("/w/" + name, text);
  let buf = ""; let last = 0;
  const flush = () => { if (buf) { post({ type: "out", text: buf, id: msg.id }); buf = ""; } };
  const t0 = performance.now();
  try {
    const r = runTool(new WebAssembly.Module(msg.wasm), ["main"], fs, { cwd: "/w", onOutput: (fd, s) => {
      buf += s; const now = performance.now(); if (now - last > 100) { last = now; flush(); } } });
    flush();
    post({ type: "done", code: r.code, ms: Math.round(performance.now() - t0), stderr: r.stderr, id: msg.id });
  } catch (e) {
    flush(); post({ type: "done", code: -1, ms: Math.round(performance.now() - t0), stderr: String(e && e.message || e), id: msg.id });
  }
}

onmessage = async (e) => {
  const msg = e.data;
  try {
    if (msg.type === "init") await init(msg.sizes);
    else if (msg.type === "compile") doCompile(msg);
    else if (msg.type === "run") doRun(msg);
  } catch (err) { post({ type: "fatal", text: String(err && err.stack || err) }); }
};
