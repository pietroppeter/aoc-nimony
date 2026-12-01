# pack.py out.pack.gz file... : files (absolute paths) into one gzip'd pack
# format: b"NPK1" u32le(len(json)) json([[path, size], ...]) data...
import sys, json, gzip, struct
out = sys.argv[1]; files = sys.argv[2:]
blobs = [open(f, "rb").read() for f in files]
head = json.dumps([[f, len(b)] for f, b in zip(files, blobs)]).encode()
data = b"NPK1" + struct.pack("<I", len(head)) + head + b"".join(blobs)
with gzip.open(out, "wb", 9) as g: g.write(data)
print(out, len(files), "files", len(data), "bytes ->", len(gzip.compress(data, 6)))
