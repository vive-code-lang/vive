"""Exercise the pinned APE AVCodec API, retained buffers and allocator failures."""
import argparse
import errno
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from alac.decoder.fixtures import unhex
from upstream.native_probe import recipe
from upstream.avclient import client_link
from ape.decoder.build import library
from ape.decoder.cursor_oracle import build as corrected_stock


def clients(stock, work, native):
    src = (stock / "src").resolve()
    rel = Path("libavcodec/apedec.c")
    patched = work / rel
    patched.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src / rel, patched)
    subprocess.run(["git", "apply", "--include=" + str(rel), HERE / "registered.patch"], cwd=work,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(work)}, check=True)
    corrected_stock(stock, work / "cursor")
    cc = recipe(stock, "src/" + str(rel), str(rel.with_suffix(".o")))
    core = PORT.parents[1] / "core"
    linkdir = work / "link"
    archive = library(linkdir, native, cc[0], core / "runtime")
    executables = []
    for name, source in (("stock", src / rel), ("surface", patched),
                         ("cursor-stock", work / "cursor/apedec.c")):
        obj = work / (name + ".o")
        cmd = cc.copy()
        redirects = [f"-Dav_{symbol}=ape_test_{symbol}" for symbol in
                     ("malloc", "freep", "fast_malloc", "fast_padded_malloc")]
        cmd[1:1] = [*redirects, "-I", linkdir, "-I", src / "libavcodec"]
        if name == "surface":
            cmd.insert(1, "-DCONFIG_LIBVIVE_APE_DECODE=1")
        cmd[cmd.index("-o") + 1] = obj
        cmd[cmd.index("-MF") + 1] = obj.with_suffix(".d")
        cmd[-1] = source
        subprocess.run(cmd, cwd=stock, check=True)
        linker = client_link(stock)
        exe = work / name
        at = linker.index("ffprobe_g")
        linker[at:at+1] = [exe, "-std=c11", "-D_DARWIN_C_SOURCE", "-I", stock, "-I", src,
                            HERE / "api.c", obj] + ([archive] if name == "surface" else [])
        subprocess.run(linker, cwd=stock, check=True)
        executables.append(exe)
    return executables


def observations(exe, extra, channels, depth, packets, mode, limit=4608, fault="none", errors=1):
    wire = b"".join(struct.pack(">I", len(data)) + data for data in (extra, *packets))
    p = subprocess.run([exe, mode, str(channels), str(depth), str(limit), fault, str(errors)],
                       input=wire, capture_output=True, check=True)
    events = re.sub(rb" @ 0x[\da-fA-F]+\]", b"]", p.stderr)
    return p.stdout, events


def extract(probe, path):
    cmd = [probe, "-v", "error", "-select_streams", "a:0", "-read_intervals", "%+#1",
           "-show_entries", "stream=extradata,channels,bits_per_raw_sample:packet=data",
           "-show_data", "-show_streams", "-show_packets", "-of", "json", path]
    r = json.loads(subprocess.check_output(cmd))
    st = r["streams"][0]
    return unhex(st["extradata"]), st["channels"], int(st["bits_per_raw_sample"]), [unhex(p["data"]) for p in r["packets"]]


def silent(channels, depth, count):
    pcm = bytes([128 if depth == 8 else 0]) * (count * channels * (depth // 8))
    crc = zlib.crc32(pcm) >> 1
    data = struct.pack(">IIII", count, 0, 0x80000000 | crc, 3) + bytes(32)
    return b"".join(data[i:i+4][::-1] for i in range(0, len(data), 4))


def check(exes, stock, samples):
    counts = {"stock_equal": 0, "upstream_cursor": 0, "backing_refusals": 0}

    def pair(*args, **options):
        ref, got = (observations(e, *args, **options) for e in exes[:2])
        if ref == got:
            counts["stock_equal"] += 1
        else:
            control = observations(exes[2], *args, **options)
            if got != control:
                raise RuntimeError((args[1:3], args[4], options, len(ref[0]), len(got[0]),
                                    ref[1][-1700:], got[1][-1700:], control[1][-500:]))
            counts["upstream_cursor"] += 1
        return got

    modes = ("direct", "public")
    for path in sorted([*samples.glob("lossless-audio/*.ape"), *samples.glob("cover_art/*.ape")]):
        extra, channels, depth, packets = extract(stock / "ffprobe", path)
        for mode in modes:
            for limit in ((4608, 997) if int.from_bytes(extra[:2], "little") >= 3900 else (4608,)):
                pair(extra, channels, depth, packets, mode, limit)
    header = struct.pack("<HHH", 3990, 5000, 0)
    for depth in (8, 16, 24):
        for channels in (1, 2):
            packet = silent(channels, depth, 2017)
            for mode in modes:
                data, _ = pair(header, channels, depth, [packet, packet], mode, 997, "flush", 9)
                # Both callers retain their raw packet after the codec is closed.
                assert data.endswith(packet)
    pkt = silent(2, 24, 2017)
    for mode in modes:
        for fault in ("filter0", "filter1", "filter2", "packet_alloc", "decoded_alloc",
                      "interim_alloc", "framebefore", "frameafter"):
            _, events = pair(header, 2, 24, [pkt, pkt], mode, fault=fault)
            assert str(-errno.ENOMEM).encode() in events, (mode, fault, events[:360])
        for bad in (b"abc", bytes(7), struct.pack("<II", 33, 4) + bytes(32),
                    struct.pack("<II", 0, 0) + bytes(20),
                    struct.pack("<II", 268435448, 0) + bytes(20)):
            pair(header, 2, 24, [bad, pkt], mode, errors=9)
        for fault in ("physical", "packetphysical"):
            _, events = observations(exes[1], header, 2, 24, [pkt, pkt], mode, fault=fault)
            assert b"-1094995529" in events, (mode, fault, events)
            counts["backing_refusals"] += 1
    return counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--samples", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    a = p.parse_args()
    stock, out = a.stock.resolve(), a.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    print(json.dumps(check(clients(stock, out, a.native), stock, a.samples.resolve()), indent=2))
