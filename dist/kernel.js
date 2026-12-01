// kernel.js: a tiny Linux "kernel" for Nimony tools compiled with
// `nimony w -d:linux -d:posix -d:nimNoLibc` and linked with
// `jorogumo w --host-imports`. Syscalls arrive as wasm imports with raw
// semantics (result or -errno). Files live in an in-memory file system.
// Works in a browser worker and in node.

const ENOENT = 2, EBADF = 9, EEXIST = 17, ENOTDIR = 20, EISDIR = 21, EINVAL = 22, ENOSYS = 38, ENOTEMPTY = 39;
const enc = new TextEncoder(), dec = new TextDecoder();

export class MemFS {
  constructor() { this.files = new Map(); this.dirs = new Set(["/"]); this.mtimes = new Map(); this.clock = 1; this.miss = null; }
  static norm(p, cwd = "/") {
    if (!p.startsWith("/")) p = cwd.replace(/\/$/, "") + "/" + p;
    const out = [];
    for (const s of p.split("/")) { if (s === "" || s === ".") continue; if (s === "..") out.pop(); else out.push(s); }
    return "/" + out.join("/");
  }
  mkdirp(p) { p = MemFS.norm(p); const parts = p.split("/").filter(Boolean); let cur = ""; for (const s of parts) { cur += "/" + s; this.dirs.add(cur); } }
  write(p, data) {
    p = MemFS.norm(p); const i = p.lastIndexOf("/"); this.mkdirp(p.slice(0, i) || "/");
    this.files.set(p, typeof data === "string" ? enc.encode(data) : data); this.mtimes.set(p, this.clock++);
  }
  get(p) {
    p = MemFS.norm(p); let d = this.files.get(p);
    if (d === undefined && this.miss) { d = this.miss(p); if (d) this.write(p, d); }
    return d;
  }
  text(p) { const d = this.get(p); return d === undefined ? undefined : dec.decode(d); }
  isDir(p) { p = MemFS.norm(p); if (this.dirs.has(p)) return true; if (this.missDir && this.missDir(p)) { this.dirs.add(p); return true; } return false; }
  remove(p) { p = MemFS.norm(p); this.files.delete(p); this.mtimes.delete(p); }
  list(dir) {
    dir = MemFS.norm(dir); const pre = dir === "/" ? "/" : dir + "/"; const names = new Map();
    for (const f of this.files.keys()) if (f.startsWith(pre)) { const rest = f.slice(pre.length); const k = rest.split("/")[0]; names.set(k, rest.includes("/") ? 4 : 8); }
    for (const d of this.dirs) if (d.startsWith(pre) && d !== dir) { const k = d.slice(pre.length).split("/")[0]; names.set(k, 4); }
    return names;
  }
}

class Exit extends Error { constructor(code) { super("exit " + code); this.code = code; } }

// Run one tool: `module` is a compiled WebAssembly.Module, `argv` its arguments
// (argv[0] = tool name). Returns {code, stdout, stderr}.
export function runTool(module, argv, fs, opts = {}) {
  let mem = null; const u8 = () => new Uint8Array(mem.buffer); const dv = () => new DataView(mem.buffer);
  const cwd = opts.cwd || "/";
  const out = [], err = [];
  const fds = new Map(); let nextFd = 3;
  const cstr = (p) => { const a = u8(); let e = p; while (a[e]) e++; return dec.decode(a.subarray(p, e)); };
  const path = (p) => MemFS.norm(cstr(p), cwd);
  const flush = (f) => {
    if (!f.dirty) return; let n = 0; for (const c of f.chunks) n += c.length;
    const all = new Uint8Array(n); let o = 0; for (const c of f.chunks) { all.set(c, o); o += c.length; }
    fs.write(f.p, all); f.data = all; f.chunks = [all]; f.dirty = false;
  };
  const statInto = (p, buf) => {
    let mode, size = 0, mt = 0;
    const d = fs.isDir(p) ? null : fs.get(p);
    if (d) { mode = 0o100644; size = d.length; mt = fs.mtimes.get(p) || 0; }
    else if (fs.isDir(p)) { mode = 0o40755; }
    else return -ENOENT;
    const v = dv(); for (let i = 0; i < 104; i++) v.setUint8(buf + i, 0);
    v.setUint32(buf + 16, mode, true); v.setUint32(buf + 20, 1, true);
    v.setBigInt64(buf + 48, BigInt(size), true);
    v.setInt32(buf + 80, 1700000000 + mt, true); v.setInt32(buf + 72, 1700000000 + mt, true); v.setInt32(buf + 88, 1700000000 + mt, true);
    return 0;
  };
  const env = {
    nim_write(fd, buf, len) {
      const bytes = u8().slice(buf, buf + len);
      if (fd === 1) out.push(dec.decode(bytes)); else if (fd === 2) err.push(dec.decode(bytes));
      else { const f = fds.get(fd); if (!f || !f.w) return -EBADF; f.chunks.push(bytes); f.dirty = true; }
      if (opts.onOutput && (fd === 1 || fd === 2)) opts.onOutput(fd, dec.decode(bytes));
      return len;
    },
    nim_exit(code) { throw new Exit(code); },
    open(pp, flags, mode) {
      const p = path(pp); const acc = flags & 3;
      if (flags & 0o200000) { if (!fs.isDir(p)) return -ENOTDIR; fds.set(nextFd, { p, dir: [...fs.list(p)], pos: 0 }); return nextFd++; }
      if (fs.isDir(p)) { if (acc !== 0) return -EISDIR; fds.set(nextFd, { p, dir: [...fs.list(p)], pos: 0 }); return nextFd++; }
      let d = fs.get(p);
      if (d === undefined) { if (!(flags & 0o100)) return -ENOENT; d = new Uint8Array(0); fs.write(p, d); }
      else if ((flags & 0o200) && (flags & 0o100)) return -EEXIST;
      if (flags & 0o1000) { d = new Uint8Array(0); fs.write(p, d); }
      fds.set(nextFd, { p, data: d, pos: (flags & 0o2000) ? d.length : 0, w: acc !== 0, chunks: [d], dirty: false });
      return nextFd++;
    },
    read(fd, buf, len) {
      if (fd === 0) return 0;
      const f = fds.get(fd); if (!f) return -EBADF; if (f.dir) return -EISDIR; flush(f);
      const n = Math.max(0, Math.min(len, f.data.length - f.pos));
      u8().set(f.data.subarray(f.pos, f.pos + n), buf); f.pos += n; return n;
    },
    close(fd) { const f = fds.get(fd); if (!f) return -EBADF; if (f.w) flush(f); fds.delete(fd); return 0; },
    lseek(fd, off, whence) {
      const f = fds.get(fd); if (!f) return -BigInt(EBADF); if (f.w) flush(f);
      const o = Number(off), len = f.data ? f.data.length : 0;
      f.pos = whence === 0 ? o : whence === 1 ? f.pos + o : len + o; return BigInt(f.pos);
    },
    stat(pp, buf) { return statInto(path(pp), buf); },
    lstat(pp, buf) { return statInto(path(pp), buf); },
    fstat(fd, buf) { const f = fds.get(fd); if (!f) return -EBADF; if (f.w) flush(f); return statInto(f.p, buf); },
    getcwd(buf, size) { const b = enc.encode(cwd + "\0"); if (b.length > size) return -34; u8().set(b, buf); return b.length; },
    readlink(pp, buf, size) {
      if (cstr(pp) !== "/proc/self/exe" || !opts.exe) return -EINVAL;
      const b = enc.encode(opts.exe); const n = Math.min(b.length, size); u8().set(b.subarray(0, n), buf); return n;
    },
    mkdir(pp) { const p = path(pp); if (fs.isDir(p) || fs.get(p)) return -EEXIST; fs.mkdirp(p); return 0; },
    rmdir(pp) { const p = path(pp); if (!fs.isDir(p)) return -ENOENT; if (fs.list(p).size) return -ENOTEMPTY; fs.dirs.delete(p); return 0; },
    unlink(pp) { const p = path(pp); if (fs.get(p) === undefined) return -ENOENT; fs.remove(p); return 0; },
    rename(a, b) { const pa = path(a), pb = path(b); const d = fs.get(pa); if (d === undefined) return -ENOENT; fs.write(pb, d); fs.remove(pa); return 0; },
    getdents64(fd, dirp, count) {
      const f = fds.get(fd); if (!f || !f.dir) return -ENOTDIR;
      let off = 0; const v = dv(), a = u8();
      while (f.pos < f.dir.length) {
        const [name, type] = f.dir[f.pos]; const nb = enc.encode(name);
        const reclen = (19 + nb.length + 1 + 7) & ~7; if (off + reclen > count) break;
        v.setBigUint64(dirp + off, BigInt(f.pos + 1), true); v.setBigInt64(dirp + off + 8, BigInt(f.pos + 1), true);
        v.setUint16(dirp + off + 16, reclen, true); v.setUint8(dirp + off + 18, type);
        a.set(nb, dirp + off + 19); a[dirp + off + 19 + nb.length] = 0;
        off += reclen; f.pos++;
      }
      return off;
    },
    clock_gettime(id, ts) { const t = Date.now(); dv().setInt32(ts, Math.floor(t / 1000), true); dv().setInt32(ts + 4, (t % 1000) * 1e6, true); return 0; },
    nanosleep() { return 0; }, getpid() { return 1; }, kill() { return 0; }, chdir() { return 0; },
    ioctl() { return -25; }, fork() { return -ENOSYS; }, execve() { return -ENOSYS; }, wait4() { return -10; },
    pipe2() { return -ENOSYS; }, dup2() { return -ENOSYS; }, setpgid() { return 0; },
  };
  const imports = { env: new Proxy(env, { get(t, k) { if (k in t) return opts.trace ? (...a) => { const r = t[k](...a); err.push("[sys] " + String(k) + "(" + a.map(x => typeof x === "number" && x > 1000 && mem ? JSON.stringify(cstr(x).slice(0, 80)) : String(x)).join(", ") + ") = " + r + "\n"); return r; } : t[k]; return () => { err.push("[kernel] missing syscall " + String(k) + "\n"); return -ENOSYS; }; } }) };
  const inst = new WebAssembly.Instance(module, imports);
  mem = inst.exports.memory;
  let code = 0;
  try {
    if (inst.exports.nim_main) {
      // argv/envp live in a fresh page at the top of memory; the allocator
      // grows past it.
      const base = mem.grow(1) * 65536; const strs = argv.map((s) => enc.encode(s + "\0"));
      let p = base + 4 * (argv.length + 2); const v = dv(); const a = u8();
      strs.forEach((s, i) => { v.setUint32(base + 4 * i, p, true); a.set(s, p); p += s.length; });
      v.setUint32(base + 4 * argv.length, 0, true); v.setUint32(base + 4 * (argv.length + 1), 0, true);
      code = inst.exports.nim_main(argv.length, base, base + 4 * argv.length) | 0;
    } else inst.exports._start();
  } catch (e) {
    if (e instanceof Exit) code = e.code;
    else { err.push("[kernel] trap: " + e.message + "\n"); code = 134; }
  }
  for (const f of fds.values()) if (f.w) flush(f);
  return { code, stdout: out.join(""), stderr: err.join("") };
}
