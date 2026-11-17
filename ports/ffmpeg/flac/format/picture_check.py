"""Compare registered FLAC muxer PICTURE blocks and error paths with stock."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link

TYPES = ("Other", "32x32 pixels 'file icon'", "Other file icon", "Cover (front)",
         "Cover (back)", "Leaflet page", "Media (e.g. label side of CD)",
         "Lead artist/lead performer/soloist", "Artist/performer", "Conductor",
         "Band/Orchestra", "Composer", "Lyricist/text writer", "Recording Location",
         "During recording", "During performance", "Movie/video screen capture",
         "A bright coloured fish", "Illustration", "Band/artist logotype", "Publisher/Studio logotype")


def build_probe(build, out, objects):
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at + 1] = [out, "-std=c11", "-I", build, "-I", (build / "src").resolve(),
                        HERE / "picture_probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return out


def pictures(data):
    if not data:
        return []
    assert data.startswith(b"fLaC")
    pos, found = 4, []
    while pos + 4 <= len(data):
        tag = data[pos]
        length = int.from_bytes(data[pos + 1:pos + 4], "big")
        if tag & 127 == 6:
            at = pos + 4
            kind, m = struct.unpack_from(">II", data, at)
            mime = data[at + 8:at + 8 + m].decode()
            at += 8 + m
            d, = struct.unpack_from(">I", data, at)
            title = data[at + 4:at + 4 + d].decode()
            at += 4 + d
            w, h, depth, palette, size = struct.unpack_from(">IIIII", data, at)
            assert palette == 0 and at + 20 + size == pos + 4 + length
            found.append((kind, mime, title, w, h, depth, size))
        pos += 4 + length
        if tag & 0x80:
            break
    return found


def pic(comment="-", codec="png", w=32, h=32, fmt="rgb24", title="-", size=11):
    return codec, str(w), str(h), fmt, comment, title, str(size)


def corpus():
    yield "all-id3-types", [pic(label.swapcase(), title=f"α {i}") for i, label in enumerate(TYPES)], list(range(21))
    yield "mime-order", [pic(codec=c, fmt="none") for c in ["mjpeg", "png", "tiff", "bmp", "webp"]], [0] * 5
    yield "unknown-comments", [pic("cover (front) suffix"), pic(" cover (front)"), pic("")], [0] * 3
    yield "repeat-front", [pic(TYPES[3], fmt="pal8"), pic(TYPES[3], fmt="rgba")], [3, 3]
    yield "duplicate-icon", [pic(TYPES[2]), pic(TYPES[2]), pic(TYPES[4])], [2, 4]
    yield "bad-icon", [pic(TYPES[1], codec="mjpeg"), pic(TYPES[1], w=31),
                       pic(TYPES[1], h=33), pic(TYPES[1])], [1]
    yield "unknown-mime", [pic(codec="rawvideo"), pic(TYPES[13])], [13]
    yield "gif-init-error", [pic(codec="gif")], []
    yield "picture-missing-at-eof", [pic(TYPES[3]), pic(TYPES[4], size=-1)], [3]
    limit = (1 << 24) - 32 - len("image/png")
    yield "largest-block", [pic(size=limit - 1)], [0]
    yield "oversize-remembers-icon", [pic(TYPES[2], size=limit), pic(TYPES[2]), pic(TYPES[4])], [4]


def main(stock, candidate, out, objects):
    out.mkdir(parents=True, exist_ok=True)
    probes = [build_probe(stock, out / "stock-picture", []),
              build_probe(candidate, out / "surface-picture", objects)]
    cases = blocks = 0
    for name, attachments, allowed in corpus():
        for explode in (0, 1):
            results = []
            for exe in probes:
                dest = out / (exe.name + ".flac")
                proc = subprocess.run([exe, dest, str(explode), *(arg for p in attachments for arg in p)],
                                      capture_output=True, check=True)
                results.append((proc.stdout, proc.stderr, dest.read_bytes()))
            assert results[0] == results[1], (name, explode, [
                (outcome, errors, len(data)) for outcome, errors, data in results])
            seen = pictures(results[0][2])
            if not explode:
                assert [p[0] for p in seen] == allowed, (name, seen)
            if name in ("all-id3-types", "picture-missing-at-eof"):
                audio = b"".join(b"AUD" + bytes((i,)) for i in (*range(1, len(attachments)+1), 255))
                assert results[0][2].endswith(audio), name
            if name == "mime-order":
                assert [p[1] for p in seen] == ["image/jpeg", "image/png", "image/tiff", "image/bmp", "image/webp"]
                assert all(p[5] == 0 for p in seen)
            if name == "all-id3-types":
                assert all((p[2], *p[3:]) == (f"α {i}", 32, 32, 24, 11) for i, p in enumerate(seen))
            blocks += len(seen)
            cases += 1
    print(f"{cases} registered muxer comparisons, {blocks} PICTURE blocks, bytes and errors matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--object", type=Path, action="append", default=[],
                   help="link rebuilt libavformat/flacenc.o and Surface workers into candidate")
    args = p.parse_args()
    main(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(), [o.resolve() for o in args.object])
