// pack.js: unpack an NPK1 pack (see tools/pack.py) into a MemFS.
export function unpack(bytes, fs, filter = null) {
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (String.fromCharCode(...bytes.subarray(0, 4)) !== "NPK1") throw new Error("not a pack");
  const hlen = dv.getUint32(4, true);
  const head = JSON.parse(new TextDecoder().decode(bytes.subarray(8, 8 + hlen)));
  let off = 8 + hlen; const names = [];
  for (const [path, size] of head) {
    if (!filter || filter(path)) { fs.write(path, bytes.subarray(off, off + size)); names.push(path); }
    off += size;
  }
  return names;
}
export async function gunzip(buf) {
  if (typeof DecompressionStream === "undefined") throw new Error("this browser has no DecompressionStream");
  const ds = new Response(new Blob([buf]).stream().pipeThrough(new DecompressionStream("gzip")));
  return new Uint8Array(await ds.arrayBuffer());
}
