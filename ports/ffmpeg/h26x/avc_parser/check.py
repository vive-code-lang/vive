"""Compare registered parser traces and decoded frames with pinned stock FFmpeg."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from h264_nal_check import pcm_fixture


def compare(builds, args, **options):
    expected, actual = (subprocess.run([build / args[0], *args[1:]], check=True,
                                      capture_output=True, **options).stdout for build in builds)
    if actual != expected:
        offset = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                      min(len(actual), len(expected)))
        raise AssertionError(f"{args}: first difference at output byte {offset}")
    return actual


def check(builds, directory):
    for build in builds:
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "client.mk", "avc-parser-client"],
                       cwd=build, check=True)
    stream, pixels = pcm_fixture()
    annexb = directory / "pcm.h264"
    annexb.write_bytes(stream)
    empty = directory / "empty"
    empty.touch()
    units = re.split(rb"\x00{2,}\x01", stream)[1:]
    sps, pps = units[:2]
    cases = [(annexb, empty, (1, 2, 3, 5, 6, 7, 17, 257, len(stream)))]
    for width in (1, 2, 3, 4):
        extra = directory / f"config-{width}"
        extra.write_bytes(b"\1" + sps[1:4] + bytes((0xfc + width - 1, 0xe1))
                          + struct.pack(">H", len(sps)) + sps
                          + b"\1" + struct.pack(">H", len(pps)) + pps)
        # Two lengths force transitions back into length-prefix parsing. A
        # truncated terminal NAL exercises read-ahead into libavcodec padding.
        encoded = directory / f"length-{width}"
        groups = [b"\x09\xf0", sps, pps, b"\x41\xc0", b"\x41\x16", b"\x65\x80", b"\x06\x80"]
        encoded.write_bytes(b"".join(len(g).to_bytes(width, "big") + g for g in groups)
                            + (8).to_bytes(width, "big") + b"\x41")
        cases.append((encoded, extra, (1, 2, 3, 5, 7, encoded.stat().st_size)))
    damaged = directory / "damaged.h264"
    damaged.write_bytes(b"".join(b"\0\0\1" + bytes([header]) + payload
                                 for header in (9, 0x41, 0x42, 0x65, 0x46, 0x47, 0x48, 0x49)
                                 for payload in (b"\xc0", b"\x18", b"\0\0\0\0\0\0",
                                                 b"\x01\x02\xff", b"\x80\xff")))
    cases.append((damaged, empty, (1, 2, 4, 6, 7, 9, 12, 19, 47, 583)))
    samples = sorted((PORT / "h264_pred_streams").glob("*.h264"))
    cases.extend((path, empty, (53, 1024, path.stat().st_size)) for path in samples)
    traces = 0
    for source, extra, chunks in cases:
        for chunk in chunks:
            for flags in (0, 1, 2):
                compare(builds, ["avc-parser-client", str(chunk), str(flags), source, extra])
                traces += 1
    decoded = 0
    for source in [annexb, *samples]:
        for pipe in (False, True):
            data = source.read_bytes() if pipe else None
            raw = compare(builds, ["ffmpeg", "-v", "error", "-threads", "1", "-f", "h264",
                                  "-i", "pipe:0" if pipe else source, "-map", "0:v",
                                  "-fps_mode", "passthrough", "-f", "rawvideo", "pipe:1"], input=data)
            if not raw or source == annexb and raw != pixels:
                raise AssertionError(source)
            decoded += 1
    print(f"{traces} public parser traces and {decoded} file/pipe decodes match stock")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check((args.stock.resolve(), args.checked.resolve()), Path(temp))
