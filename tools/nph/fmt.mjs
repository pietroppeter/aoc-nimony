// Formats Nim code from stdin with app/assets/nph.js.gz, as the app's Format button does.
// Prints the formatted code, or "error: ..." and exits 1. Used by the devlog post on nph.
// Run from the repo root: node tools/nph/fmt.mjs < code.nim
import fs from "node:fs";
import zlib from "node:zlib";
import vm from "node:vm";
import { fileURLToPath } from "node:url";

const js = fileURLToPath(new URL("../../app/assets/nph.js.gz", import.meta.url));
const ctx = {}; vm.createContext(ctx);
vm.runInContext(zlib.gunzipSync(fs.readFileSync(js)).toString(), ctx);
const r = ctx.nphFormatImpl(fs.readFileSync(0, "utf8"));
if (r[0] === "O") process.stdout.write(r.slice(1));
else { process.stdout.write("error: " + r.slice(1)); process.exit(1); }
