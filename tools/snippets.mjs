// snippets.mjs: compiles and runs Nimony code samples with the app itself (its wasm
// tools, in headless Chromium), and writes each sample's output next to it.
// Usage: node tools/snippets.mjs blog/snippets/<post>/*.nim   (from the repo root, after dist/ is built)
// For `x.nim` it writes `x.out`: stdout, then "exit code N" and stderr when the run fails,
// or "compile error" and the message. Posts include both files at build time. A sample meant
// not to compile starts with the line `# expect: compile error`. If `x.input` exists it is the
// program's input.txt. It also writes `x.url`: a share link that opens the sample in the app.
import http from "node:http";
import { readFile, writeFile } from "node:fs/promises";
import { extname, join, resolve } from "node:path";
import { createRequire } from "node:module";
const { chromium } = createRequire(import.meta.url)("playwright"); // global install: NODE_PATH=$(npm root -g)

const files = process.argv.slice(2);
if (!files.length) { console.error("usage: node tools/snippets.mjs file.nim..."); process.exit(2); }
const dist = resolve("dist");
const types = { ".html": "text/html", ".js": "text/javascript", ".json": "application/json", ".txt": "text/plain" };
const server = http.createServer(async (req, res) => {
  const p = decodeURIComponent(new URL(req.url, "http://x").pathname);
  try {
    const body = await readFile(join(dist, p === "/" ? "index.html" : p));
    res.writeHead(200, { "content-type": types[extname(p)] || "application/octet-stream" }); res.end(body);
  } catch { res.writeHead(404); res.end(); }
}).listen(0);
const port = server.address().port;
const browser = await chromium.launch();
const page = await browser.newPage();
await page.goto(`http://localhost:${port}/index.html`);
await page.evaluate(() => new Promise((ok, ko) => {
  const w = new Worker("worker.js", { type: "module" }); window.__w = w;
  w.onmessage = (e) => { if (e.data.type === "ready") ok(); else if (e.data.type === "fatal") ko(e.data.text); };
  w.postMessage({ type: "init", sizes: SIZES });
}));
let failed = 0;
for (const f of files) {
  const code = await readFile(f, "utf8");
  let input = null;
  try { input = await readFile(f.replace(/\.nim$/, ".input"), "utf8"); } catch {}
  const files = input === null ? {} : { "input.txt": input };
  const out = await page.evaluate(([code, files]) => new Promise((ok) => {
    const id = Math.random();
    window.__w.onmessage = (e) => {
      const m = e.data; if (m.id !== id) return;
      if (m.type === "compileError") ok("compile error\n" + m.text);
      if (m.type === "compiled") {
        const r = new Worker("worker.js", { type: "module" }); let text = "";
        r.onmessage = (x) => {
          if (x.data.type === "out") text += x.data.text;
          if (x.data.type === "done") { r.terminate(); ok(text + (x.data.code ? `exit code ${x.data.code}\n${x.data.stderr || ""}` : "")); }
        };
        r.postMessage({ type: "run", id, wasm: m.wasm, files });
      }
    };
    window.__w.postMessage({ type: "compile", id, code });
  }), [code, files]);
  await writeFile(f.replace(/\.nim$/, ".out"), out);
  // the app's share format (payload in app.nim) packed as packShare in index.src.html does
  const shared = "aoc-nimony 1\nby devlog\nday 2024 1\ncode\n" + code.replace(/^# expect: compile error\n/, "");
  const url = "https://pietroppeter.github.io/aoc-nimony/#s=" + await page.evaluate(async (text) => {
    const z = new Blob([new TextEncoder().encode(text)]).stream().pipeThrough(new CompressionStream("deflate-raw"));
    const b = new Uint8Array(await new Response(z).arrayBuffer());
    let bin = ""; for (const x of b) bin += String.fromCharCode(x);
    return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
  }, shared);
  await writeFile(f.replace(/\.nim$/, ".url"), url + "\n");
  const bad = out.startsWith("compile error") !== code.startsWith("# expect: compile error");
  if (bad) failed++;
  console.log((bad ? "✗ " : "✓ ") + f);
}
await browser.close(); server.close();
process.exit(failed ? 1 : 0);
