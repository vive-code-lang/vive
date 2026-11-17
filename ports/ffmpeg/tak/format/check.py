"""Compare the actual TAK demuxer, metadata allocations and raw/bounded packet dispatch with FFmpeg."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages.tak_format import package
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object


def probes(stock, tmp, native):
    rel = Path(package.caller + ".c")
    source = overlay(stock, tmp, package)
    cc = compile_recipe(stock, rel)[0]
    link = tmp / "link"
    lib = package.library(link, native, cc, CORE / "runtime")
    # Codec parameters own the padded STREAMINFO buffer after successful parse.
    # Observe its eventual free as well as frees inside the registered demuxer.
    cleanup = Path("libavcodec/codec_par.c")
    owner = registered_object(stock, cleanup, stock / "src" / cleanup, tmp / "parameters.o",
                              "-Dav_freep=tak_test_freep")
    flags = ["-Dav_malloc=tak_test_malloc", "-Dav_freep=tak_test_freep",
             "-Davformat_new_stream=tak_test_new_stream", "-Dav_get_packet=tak_test_packet"]
    apps = []
    for arm, path, extra, libraries in (("stock", stock / "src" / rel, [], []),
                                        ("surface", source, ["-DCONFIG_LIBVIVE_TAK_FORMAT=1", "-I" + str(link)], [lib])):
        obj = registered_object(stock, rel, path, tmp / (arm + ".o"), *flags, *extra)
        apps.append(link_client(stock, HERE / "api.c", tmp / arm, [obj, owner], libraries))
    return apps


def meta(kind, payload, *, checksum=True, bad=False):
    if checksum:
        crc = 0xb704ce
        for byte in payload:
            crc ^= byte << 16
            for _ in range(8):
                crc = ((crc << 1) ^ (0x864cfb if crc & 0x800000 else 0)) & 0xffffff
        payload += (crc ^ bool(bad)).to_bytes(3, "little")
    return bytes([kind]) + len(payload).to_bytes(3, "little") + payload


def bound(position, size):
    return position.to_bytes(5, "little") + size.to_bytes(3, "little")


def ape_title():
    text = b"TAK demux fixture"
    item = struct.pack("<II", len(text), 0) + b"Title\0" + text
    footer = b"APETAGEX" + struct.pack("<IIII", 2000, len(item) + 32, 1, 0) + bytes(8)
    return item + footer


def read(exe, data, mode, seek, strict, packet, quantum, ioerror, fault, budget):
    args = [exe, mode, *map(str, (seek, strict, packet, quantum, ioerror, fault, budget))]
    result = subprocess.run(args, input=struct.pack(">I", len(data))+data, capture_output=True)
    assert result.returncode == 0, (args, result.returncode, result.stderr[-1200:])
    fields = {}
    for line in result.stderr.decode(errors="replace").splitlines():
        key, _, text = line.partition(" ")
        if key == "LOG":
            # Native diagnostics can print the AVClass address as part of the text.
            text = re.sub(r' @ 0x[\da-f]+\]', ']', text)
        fields.setdefault(key, []).append(text)
    messages = []
    pos = 0
    while pos < len(result.stdout):
        size, = struct.unpack_from(">I", result.stdout, pos)
        pos += 4
        messages.append(result.stdout[pos:pos+size])
        pos += size
    assert pos == len(result.stdout)
    return messages, fields


def check(apps, original):
    counts = Counter()
    old = original.read_bytes()
    stream_bytes = int.from_bytes(old[5:8], "little")
    assert old[:5] == b"tBaK\x01"
    info = old[8:8+stream_bytes-3]
    assert meta(1, info) == old[4:8+stream_bytes]
    payload = bytes((31*i + i//11) & 255 for i in range(2081))
    end = bytes(4)

    def file(*blocks, tail=payload):
        return b"tBaK" + b"".join(blocks) + end + tail

    def same(group, wire, mode="direct", seek=0, strict=0, packet=257, quantum=73, ioerror=-1, fault="none", budget=20):
        opts = mode, seek, strict, packet, quantum, ioerror, fault, budget
        a, b = (read(exe, wire, *opts) for exe in apps)
        assert a == b, (group, opts, len(wire), [len(x) for x in a[0]][:16],
                        [len(x) for x in b[0]][:16], a[1], b[1])
        counts[group] += 1
        return a

    for mode in ("direct", "public"):
        for seek, quantum in ((0,1),(0,73),(1,257)):
            frames, ev = same("original", old, mode, seek, quantum=quantum, budget=20)
            assert ev["PROBE"] == ["50"] and ev["OPEN"] == ["0"]
            assert frames[0] == info and frames[-1] == frames[1]

    for total in (0,1,1023,1024,1025,2051,3000,1 << 34):
        wire = file(meta(7, bound(total,0)))
        for seek in (0,1):
            frames, ev = same("last_frame", wire, seek=seek)
            body = frames[1:-1] if len(frames) > 1 else []
            assert b"".join(body) == payload[:total]
            if total == 2051:
                assert list(map(len, body)) == [1024,1024,3]
    cases = {
        "all": file(meta(129,info),meta(4,b"\x01"),meta(6,bytes(range(16))),meta(2,b"seek",checksum=False),meta(5,b"pad",checksum=False),meta(7,bound(1070,5))),
        "mixed_flags": file(meta(132,b"\x02\x03\x04"),meta(134,bytes(16)),meta(255,b"extra",checksum=False)),
        "duplicate_info": file(meta(1,info),meta(1,info)), "invalid_info": file(meta(1,b"\x01")),
        "short_last": file(meta(7,bytes(7))), "long_last": file(meta(7,bytes(9))),
        "empty_last": file(meta(7,b"")), "short_md5": file(meta(6,bytes(15))),
        "long_md5": file(meta(6,bytes(17))), "short_encoder": file(meta(4,b"")),
        "repeated_last": file(meta(7,bound(2000,0)),meta(7,bound(700,1))),
        "end_declared_size_ignored": b"tBaK\0\3\0\0xyz"+payload,
        "no_magic": b"tFake"+payload, "no_last": file(meta(1,info)),
        "unknown_skip": file(meta(91,b"arbitrary unknown metadata",checksum=False)),
        "bad_info_crc": file(meta(1,info,bad=True)), "bad_last_crc": file(meta(7,bound(0,5),bad=True)),
        "bad_md5_crc": file(meta(6,bytes(16),bad=True)), "bad_encoder_crc": file(meta(4,b"abc",bad=True)),
        "ape": file(meta(1,info),meta(7,bound(len(payload),0)),tail=payload+ape_title()),
    }
    for name, wire in cases.items():
        for mode in ("direct","public"):
            for seek, strict in ((0,0),(1,0),(1,1)):
                frames, ev = same("metadata", wire, mode, seek, strict)
                if name.startswith("bad_"):
                    assert any("CRC error" in line for line in ev["LOG"]), (name, ev)
                    assert (ev["OPEN"] != ["0"]) == bool(strict)
                if name == "ape" and seek:
                    assert ev["TAG"] == ["Title=TAK demux fixture"], ev
                if name == "repeated_last":
                    assert b"".join(frames[1:-1]) == payload[:701]

    sequence = file(meta(4,b"encoder"), meta(7,bound(12,1)), meta(1,info), meta(6,bytes(16)))
    for n in (0,1,3,4,5,7,8,10,13,17,21,27,33,40,47,54,60,65,69):
        same("truncated", sequence[:n])
    for seek in (0,1):
        for pos in (5,10,15,31,46,63,68):
            same("io_error", sequence, seek=seek, quantum=3, ioerror=pos)
        for fault in ("stream","alloc1","alloc2","alloc3","packet"):
            frames, ev = same("allocation", sequence, seek=seek, fault=fault, quantum=29)
            if fault != "packet":
                assert ev["OPEN"] == ["-12"], (fault,ev)
            else:
                assert ev["PACKET"][0].startswith("-5 ")
    return dict(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("sample", type=Path, help="FATE lossless-audio/luckynight-partial.tak")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        results = check(probes(args.stock.resolve(), Path(tmp), args.native.resolve()), args.sample)
        print(json.dumps(results))
        if args.report:
            args.report.write_text(json.dumps(results,indent=2)+"\n")
