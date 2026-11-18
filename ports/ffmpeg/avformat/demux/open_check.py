"""Compare the input lifecycle, probe decisions and public packet history with FFmpeg 8.1.1."""
import argparse
import difflib
from pathlib import Path
import struct
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, output, objects):
    cmd = client_link(build)
    i = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    cmd[i:i + 1] = [output, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "open_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    return output


def fixtures(stock, directory):
    # These inputs must probe as AAC and MPEG video from packet payload alone.
    audio = directory / "audio.adts"
    audio.write_bytes((bytes.fromhex("fff15080021ffc") + bytes(9)) * 70)
    video = directory / "video.m2v"
    subprocess.run([stock / "ffmpeg", "-nostdin", "-v", "error", "-y", "-f", "lavfi",
                    "-i", "color=size=32x32:rate=25", "-frames:v", "12", "-g", "2",
                    "-c:v", "mpeg2video", "-f", "mpeg2video", video], check=True)

    def chunk(name, data):
        return struct.pack(">I", len(data)) + name + data + struct.pack(">I", zlib.crc32(name + data))

    def frame(name, data):
        return name + struct.pack(">I", len(data)) + bytes(2) + data

    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 0, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(bytes(2))) + chunk(b"IEND", b""))
    tags = (frame(b"TIT2", b"\x00tag title")
            + frame(b"APIC", b"\x00image/png\x00\x03cover\x00" + png)
            + frame(b"CHAP", b"chapter-1\x00" + struct.pack(">IIII", 10, 42, 0xffffffff, 0xffffffff)
                    + frame(b"TIT2", b"\x00chapter title"))
            + frame(b"PRIV", b"vive.test\x00A\x00B"))
    size = bytes((len(tags) >> shift) & 127 for shift in (21, 14, 7, 0))
    mp2 = subprocess.check_output([stock / "ffmpeg", "-nostdin", "-v", "error", "-f", "s16le",
                                  "-ar", "44100", "-ac", "1", "-i", "pipe:0", "-c:a", "mp2",
                                  "-f", "mp2", "pipe:1"], input=bytes(23040))
    tagged = directory / "tagged.mp3"
    tagged.write_bytes(b"ID3\x03\x00\x00" + size + tags + mp2)
    return tagged, audio, video


def run(client, args):
    return subprocess.check_output([client, *args])


def compare(name, original, candidate, out):
    if candidate == original:
        return
    a, b = out / f"{name}-stock.diff", out / f"{name}-surface.diff"
    a.write_bytes(original)
    b.write_bytes(candidate)
    lines = difflib.unified_diff(original.decode().splitlines(), candidate.decode().splitlines(),
                                 fromfile="stock", tofile="surface", n=2)
    diagnostic = "\n".join(line[:240] for _, line in zip(range(14), lines))
    raise ValueError(f"{name} differs. Traces: {a}, {b}\n{diagnostic}")


def check(stock, candidate, out, objects=(), samples=None):
    out.mkdir(parents=True, exist_ok=True)
    clients = [client(stock, out / "stock-open", ()),
               client(stock if objects else candidate, out / "surface-open", objects)]
    inputs = fixtures(stock, out)
    old, new = [run(exe, inputs) for exe in clients]
    compare("lifecycle", old, new, out)
    (out / "lifecycle.txt").write_bytes(old)
    # Exercise the effectful branches in the independent binary before counting them.
    for event in (b"minimum score same codec", b"detected aac", b"detected mpegvideo",
                  b"Failed to reallocate probe buffer", b"chapter title", b"header wins",
                  b"id3v2_priv.vive.test", b"read_close", b"image2 closes handle"):
        if event not in old:
            raise ValueError(f"stock fixture did not reach {event!r}")
    print(f"{old.count(b'case ')} input/probe histories matched, including "
          f"{sum(line.startswith(b'buffer ') for line in old.splitlines())} packet-buffer operations")
    media = [inputs[0], inputs[2]]
    if samples:
        media += [samples / name for name in ("id3v2/id3v2_priv.mp3", "id3v2/lang_xxx.mp3",
                  "mpegts/h264small.ts", "filter/out-of-phase-1000hz.flac", "ogg/bear.ogv")]
    for path in media:
        old, new = [run(exe, ("media", path)) for exe in clients]
        compare(path.stem, old, new, out)
        if b"open=0 null=0" not in old or b"read=0" not in old:
            raise ValueError(f"stock did not open and read {path}")
        print(f"{path.name}: matched open, stream discovery, {old.count(b'read=0')} packets and close")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="official FATE samples")
    parser.add_argument("--object", type=Path, default=[], action="append",
                        help="candidate demux object and checked archive in link order")
    args = parser.parse_args()
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [p.resolve() for p in args.object], args.samples.resolve() if args.samples else None)
