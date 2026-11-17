"""Compare the Surface T.35 and unregistered readers against a pinned stock libavcodec."""
import argparse
import ctypes
import random
import shlex
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def corpus():
    prefixes = ["ff", "b4005000", "b5003144544731", "b5003147413934", "b5003154657374",
                "b55890", "b5003c000104", "2600040005", "26ffff", "000001", "b500ff"]
    rng = random.Random(0xA53)
    for prefix in map(bytes.fromhex, prefixes):
        for i in range(len(prefix) + 1):
            yield 4, prefix[:i]
        for tail in [b"\0", b"\x40", b"\x40\x0f", b"\x01\x40" + bytes(32),
                     b"\x03\x41\x00\xfcab\xff", *[rng.randbytes(i) for i in range(27)]]:
            yield 4, prefix + tail
    for text in [b"", b"x264", b"x264-core1", b"x264\t-\ncore+29", b"x264 - core 00001",
                 b"x264 - core -3", b"x264 - core 4294967297", b"x264 - core 9223372036854775808",
                 b"x264 - core -9223372036854775809", b"x264 - core +8\0junk", b"x264 - CORE 5"]:
        yield 5, bytes(range(16)) + text
    for payload in ("0100", "01800000", "0180ffff", "0200"):
        yield 4, bytes.fromhex("b55890" + payload)
    for size in range(17):
        yield 5, bytes(size)


def run(stock, out, cc):
    out.mkdir(exist_ok=True, parents=True)
    source = HERE / "userdata.vive"
    native = ROOT / "core/.lake/build/bin/nativeC"
    worker = out / "userdata.c"
    with worker.open("w") as f:
        subprocess.run([native, "export", source, "common_sei_userdata", "vive_common_sei_userdata",
                        "--trust-foreign-module", source], stdout=f, check=True)
    libs = [stock / f"libav{lib}/libav{lib}.a" for lib in ("codec", "util")]
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if line.startswith("EXTRALIBS-"))
    flags = shlex.split(config["EXTRALIBS-avcodec"] + " " + config["EXTRALIBS-avutil"])
    so = out / "userdata-probe.so"
    subprocess.run([cc, "-shared", "-fPIC", "-O2", "-std=c11", "-I", ROOT / "core/runtime",
                    "-I", stock, "-I", stock / "src", "-include", HERE / "userdata_abi.h",
                    HERE / "userdata_probe.c", worker, *libs, *flags, "-o", so], check=True)
    probe = ctypes.CDLL(str(so)).probe_userdata
    report = (ctypes.c_int * 6)()
    count = 0
    for kind, data in corpus():
        padded = ctypes.create_string_buffer(data, len(data) + 64)
        for hevc in (0, 1):
            for limit in (-1, 0, 8):
                matched = probe(padded, len(data), kind, hevc, limit, report)
                if matched != 1:
                    raise AssertionError((data.hex(), kind, hevc, limit, matched, list(report)))
                count += 1
    print(f"{count} stock/candidate user-data status, cursor and retained-state comparisons passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    run(args.stock.resolve(), args.out.resolve(), args.cc)
