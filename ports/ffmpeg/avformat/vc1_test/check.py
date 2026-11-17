"""Compare VC-1 test-format stream state, packet failures, files and pipes to FFmpeg."""
import argparse
import itertools
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def frame(data=b"", pts=0, flags=0):
    return struct.pack("<II", len(data) | flags << 24, pts) + data


def header(extra=b"abcd", fps=25, marker=12):
    return (b"\x03\0\0\xc5" + struct.pack("<I", len(extra)) + extra +
            struct.pack("<IIIIII", 144, 176, marker, 0x80000000, 0, fps))


def inputs():
    payload = frame(b"first", 12, 0x80) + frame(b"second", 0xffffffff, 0x7f) + frame(b"", 0)
    for size, fps, marker in itertools.product((0, 3, 4, 5, 16), (0, 1, 25, 1000, 0xffffffff), (0, 12)):
        yield header(bytes(range(size)), fps, marker) + payload
    full = header() + payload
    for end in range(len(full) + 1):
        yield full[:end]
    for mal in (0, 3, 4, 64, 0xffffffff):
        yield full[:4] + struct.pack("<I", mal) + full[8:]
    for flag in (0, 1, 0x7f, 0x80, 0xfe, 0xff):
        yield header() + frame(b"", 42, flag) + frame(b"tail", 0x80000000, flag)
    for magic in (0, 0xc4, 0xc6, 0xff):
        yield full[:3] + bytes([magic]) + full[4:]


def run(args, data=None, **options):
    return subprocess.run(args, input=data, capture_output=True, check=True, **options)


def messages(data):
    return re.sub(rb" @ 0x[\da-fA-F]+", b"", data)


def check(stock, candidate, clips, output):
    for build in (stock, candidate):
        run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "rcv-client"], cwd=build)
    data = list(inputs())
    cases = [(blob, chunk, behavior) for blob in data for chunk in (0, 2, 31)
             for behavior in (0, 1, 2, 3)]
    records = b"".join(struct.pack(">IBB", len(blob), chunk, mode) + blob for blob, chunk, mode in cases)
    for args, wire in (([], records), (["write"], None)):
        results = [run([build / "rcv-client", *args], wire) for build in (stock, candidate)]
        first, second = results
        if first.stdout != second.stdout or messages(first.stderr) != messages(second.stderr):
            raise ValueError(f"VC-1 callback mismatch in {args or ['read']}")
    # This output stream has no four-byte WMV3 configuration to write.
    run([candidate / "rcv-client", "missing"])
    table = {}
    for clip in clips:
        planes = {}
        for piped in (False, True):
            src = "pipe:0" if piped else clip
            data = clip.read_bytes() if piped else None
            outputs = []
            for build in (stock, candidate):
                probe = run([build / "ffprobe", "-v", "error", "-show_streams", "-show_packets",
                             "-show_entries", "stream=width,height,codec_name,time_base,duration_ts:"
                             "packet=pts,dts,duration,pos,size,flags", "-of", "json", src], data).stdout
                decoded = run([build / "ffmpeg", "-v", "error", "-threads", "1", "-i", src, "-map",
                               "0:v:0", "-f", "framemd5", "pipe:1"], data).stdout
                for seekable in (False, True):
                    dest = output / f"{build.name}-{clip.stem}-{int(piped)}.rcv" if seekable else "pipe:1"
                    result = run([build / "ffmpeg", "-v", "error", "-y", "-i", src, "-map", "0:v:0",
                                  "-c", "copy", "-f", "vc1test", dest], data)
                    encoded = dest.read_bytes() if seekable else result.stdout
                    outputs.append((probe, decoded, encoded))
            if outputs[:2] != outputs[2:] or not outputs[0][2]:
                raise ValueError((clip.name, piped))
            stream, pixels, pipe = outputs[0]
            count = len(json.loads(stream)["packets"])
            if int.from_bytes(pipe[:3], "little") or int.from_bytes(outputs[1][2][:3], "little") != count:
                raise ValueError("wrong frame count on seekable or streamed output")
            planes["pipe" if piped else "file"] = dict(packets=count, bytes=len(pipe),
                frames=sum(line.startswith(b"0,") for line in pixels.splitlines()))
        table[clip.name] = planes
    return {"read_histories": len(cases), "write_histories": 48, "clips": table}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("samples", nargs="+", type=Path)
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        result = check(a.stock.resolve(), a.candidate.resolve(), [x.resolve() for x in a.samples], Path(d))
    if a.report:
        a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
