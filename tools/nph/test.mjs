// Checks app/assets/nph.js.gz: nph's own tests (tests/before -> tests/after) must match,
// and the other files given are formatted twice (errors and a second pass that changes the
// code again are listed, not failures). Exits 1 only when an nph test differs.
// Run: node tools/nph/test.mjs wbuild/nph-src [more .nim files or folders...]
import fs from "node:fs";
import path from "node:path";
import zlib from "node:zlib";
import vm from "node:vm";

const ctx = {}; vm.createContext(ctx);
vm.runInContext(zlib.gunzipSync(fs.readFileSync("app/assets/nph.js.gz")).toString(), ctx);
const fmt = (s) => { const r = ctx.nphFormatImpl(s); return { ok: r[0] === "O", text: r.slice(1) }; };

const [nphDir, ...rest] = process.argv.slice(2);
let failed = 0;
const before = path.join(nphDir, "tests/before"), after = path.join(nphDir, "tests/after");
let same = 0;
for (const f of fs.readdirSync(before).filter((f) => f.endsWith(".nim")).sort()) {
  const r = fmt(fs.readFileSync(path.join(before, f), "utf8"));
  if (r.ok && r.text === fs.readFileSync(path.join(after, f), "utf8")) same++;
  else { failed++; console.log("nph test differs:", f); }
}
console.log(`nph tests: ${same} match`);
const files = [];
const walk = (p) => fs.statSync(p).isDirectory() ? fs.readdirSync(p).forEach((e) => walk(path.join(p, e))) : p.endsWith(".nim") && files.push(p);
rest.forEach(walk);
const stats = { unchanged: 0, formatted: 0, error: 0, unstable: 0 };
for (const f of files) {
  const src = fs.readFileSync(f, "utf8");
  let r; try { r = fmt(src); } catch (e) { r = { ok: false, text: String(e) }; }
  if (!r.ok) { stats.error++; console.log("error:", f, "|", r.text.trim().split("\n")[0]); continue; }
  const again = fmt(r.text);
  if (!again.ok || again.text !== r.text) { stats.unstable++; console.log("second pass changes it again:", f); }
  stats[r.text === src ? "unchanged" : "formatted"]++;
}
if (files.length) console.log(`files: ${JSON.stringify(stats)}`);
process.exit(failed ? 1 : 0);
