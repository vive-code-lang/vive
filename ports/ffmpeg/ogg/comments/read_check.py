"""Compare VorbisComment metadata, chapter and picture parsing, including input restoration."""
import argparse
import base64
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def block(fields, *, vendor=b"vendor", count=None, tail=b""):
    word = lambda n: struct.pack("<I", n)
    return (word(len(vendor)) + vendor + word(len(fields) if count is None else count) +
            b"".join(word(len(f)) + f for f in fields) + tail)


def cases():
    for n in range(12):
        yield bytes(n)
    for vendor in (b"", b"\0", b"opaque\xff"):
        for cnt in (0, 1, 5, 0xffffffff):
            yield block([b"TRACKNUMBER=03", b"tracknumber=04", b"seed=new", b"k=one=two"],
                        vendor=vendor, count=cnt)
    yield block([b"=missing", b"no-equals", b"zero=", b"x\0rest=value", b"\0k=v", b"v=a\0b"])
    for stamp in (b"01:02:03.004", b"1:2:3.4", b"+1:-2: 3.4", b"\t-1:0:0.-01",
                  b"013:02:03.4", b"01 :02:03.4", b"01:02:03", b"01:02:03.1234tail"):
        yield block([b"cHaPtEr001NAME=before", b"CHAPTER001=" + stamp, b"chapTER001xxname=after",
                     b"CHAPTER12=" + stamp, b"chapter12NAME=two", b"CHAPTER+1=" + stamp])
    mime = b"image/png"
    picture = (struct.pack(">II", 3, len(mime)) + mime + struct.pack(">I", 4) + b"test" +
               struct.pack(">IIIII", 32, 16, 24, 0, 8) + b"\x89PNG\r\n\x1a\n")
    for encoded in (b"!", b"=", b"AA\0Z", base64.b64encode(picture)):
        yield block([b"metadata_block_picture=" + encoded, b"artist=next"])
    for n in (1, 2, 3, 4, 7, 20, 0xffffffff, 0x80000000):
        yield struct.pack("<III", 0, 2, n) + b"x=1"
        yield struct.pack("<II", n, 0)
    rng = random.Random(14823)
    for _ in range(128):
        fields = [rng.choice((b"seed", b"TiTlE", b"CHAPTER001", b"x\0", b"=k")) + b"=" +
                  rng.randbytes(rng.randrange(13)) for i in range(rng.randrange(1, 8))]
        body = block(fields, count=rng.randrange(10), tail=rng.randbytes(rng.randrange(5)))
        yield body[:rng.randrange(1, len(body)+1)]


def probe(build, exe, objects, data):
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at+1] = [exe, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                      HERE / "read_probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.run([exe], input=data, capture_output=True, check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--object", type=Path, action="append", default=[])
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    specimens = list(cases())
    data = b"".join(struct.pack("<IB", len(b), mode) + b for b in specimens for mode in (0, 1, 2))
    ref = probe(a.stock.resolve(), out / "stock-reader", [], data)
    got = probe(a.candidate.resolve(), out / "surface-reader", [x.resolve() for x in a.object], data)
    if ref.stdout != got.stdout:
        for i, (left, right) in enumerate(zip(ref.stdout.split(b"case "), got.stdout.split(b"case "))):
            if left != right:
                raise RuntimeError(f"case {i-1} differs: {left!r} vs {right!r}")
        raise RuntimeError("different output lengths")
    if ref.stderr != got.stderr:
        raise RuntimeError("different reader diagnostics")
    print(f"{len(specimens)*3} matching public reads, stream flags, dictionaries, chapters, pictures and diagnostics")
