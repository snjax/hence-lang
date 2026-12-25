"""repack.py [--bundle] [ARCHIVE]: gives the archive of `npm run bundle` the same bytes on every machine. Without a name it takes
the one in dist/. With --bundle it first runs `npm run bundle` itself.

npm compresses with the zlib of its Node. Ubuntu's Node uses that of the system, the official one brings its own, and they give
other bytes for the same files. Python's zlib depends on the system too. The engine inside is compressed already, so here the tar is
only wrapped, without a compressor: gzip with stored blocks of fixed size, no name and no time."""
import gzip
import hashlib
import os
import struct
import subprocess
import sys
import zlib
from pathlib import Path

BLOCK = 65535


def stored(data):
    """A gzip file with this content that no compressor has touched."""
    out = [bytes([0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 255])]
    for i in range(0, max(len(data), 1), BLOCK):
        part = data[i:i+BLOCK]
        out += [struct.pack("<BHH", i + BLOCK >= len(data), len(part), len(part) ^ 0xFFFF), part]
    return b"".join([*out, struct.pack("<II", zlib.crc32(data), len(data) & 0xFFFFFFFF)])


def repack(path):
    data = gzip.decompress(path.read_bytes())
    new = stored(data)
    if gzip.decompress(new) != data:
        raise SystemExit("the new archive has other contents")
    beside = path.with_name(path.name + ".new")
    beside.write_bytes(new)
    os.replace(beside, path)
    return hashlib.sha256(new).hexdigest()


if __name__ == "__main__":
    root, names = Path(__file__).resolve().parents[1], sys.argv[1:]
    if names[:1] == ["--bundle"]:
        names = names[1:]
        subprocess.run(["npm", "run", "bundle"], cwd=root, check=True)
    found = [Path(x) for x in names] or sorted((root / "dist").glob("hence-lang-cli-*.tgz"))
    if len(found) != 1:
        raise SystemExit("name one archive, there are " + str(len(found)))
    print(f"{repack(found[0])}  {found[0].name}")
