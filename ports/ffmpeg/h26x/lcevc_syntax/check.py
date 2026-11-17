"""Compare LCEVC CBS descriptor traces and registered public read/write and metadata sessions."""
import argparse
import os
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.lcevc_cbs.check import KEY, FILL, client, encoded, lvcc, records
from h26x.lcevc_syntax.build import ROOTS
from qoi_upstream_check import link_line


def packed(fields):
    bits = "".join(f"{value:0{width}b}" for width, value in fields)
    return int(bits.ljust((len(bits) + 7) // 8 * 8, "0"), 2).to_bytes((len(bits) + 7) // 8, "big")


def descriptor_inputs():
    randoms = random.Random(230942)
    global_fields = [(1, 1), (6, 63), (1, 1), (2, 2), (2, 3), (2, 2),
                     (1, 1), (1, 1), (1, 1), (1, 1), (3, 4), (1, 1), (2, 2), (2, 1),
                     (2, 3), (2, 3), (1, 1), (1, 1), (4, 1), (4, 9), (8, 200),
                     *((16, v) for v in (66, 300, 2000, 65535)), (4, 5), (4, 9),
                     (16, 256), (16, 512), (5, 15), (1, 1), (2, 3), (16, 1920), (16, 1080), (8, 31)]
    all_picture = [(1, 0), (3, 5), (1, 1), (1, 1), (1, 0), (1, 1), (15, 555), (1, 1),
                   (1, 1), (7, 27), (15, 1024), (1, 1), *((8, 7 * i) for i in range(32)),
                   (1, 1), (7, 55), (2, 2), (1, 0), (5, 11)]
    vui = [(8, 1), (1, 1), (8, 255), (16, 180), (16, 0xfabc),
           (1, 1), (1, 1), (1, 1), (3, 5), (1, 1), (1, 1), (8, 1), (8, 16),
           (8, 9), (1, 1), (3, 2), (5, 6)]
    fixtures = [
        (0, 0, b"\x23\x20\x00\x7f\x81\x00\x81\x80\x00"),
        (0, 0, bytes.fromhex("f0 20 ff 8f ff ff ff 7f 00 00 00")),
        (0, 0, bytes.fromhex("23 20") + b"\x80"*10 + bytes(4)),
        (0, 0, bytes.fromhex("23 20") + b"\xff"*10 + bytes(4)),
        (1, 0, packed(global_fields)), (1, 128, bytes(4)),
        (2, 13, packed(all_picture)), (2, 13, bytes.fromhex("80")),
        (2, 145, bytes(4)), (3, 95, bytes(range(1, 61))),
        (5, 0, packed(vui)), (5, 128, b"\x01\x00"),
        (5, 0, bytes.fromhex("00 02 00 06 00 16")),
        (5, 0, bytes.fromhex("00 03 47 6e 73")),
        (5, 0, bytes.fromhex("00 04 b5 15 68 27")),
        (5, 0, bytes.fromhex("02 24 68 ef")),
        (6, 0, b"\xaa"*13), (6, 0, b"\xaa\xaa\x87"),
    ]
    for type in (0, 1, 2, 3, 5, 6):
        fixtures.extend((type, randoms.randrange(128), randoms.randbytes(randoms.randrange(2, 40)))
                        for _ in range(12))
    tape = bytearray()
    count = 0
    for type, flags, data in fixtures:
        limits = list(range(0, 8*len(data)+1)) if len(data) <= 14 else [0, 1, 7, 8, 17, 8*len(data)-1, 8*len(data)]
        for bits, capacity in [(v, len(data) + 32) for v in limits] + [(8*len(data), n) for n in range(len(data)+1)]:
            tape.extend(struct.pack(">BBHHH", type, flags, bits, capacity, len(data)))
            tape.extend(data)
            count += 1
    return bytes(tape), count


def probe(build, tmp, label, cc):
    obj, exe = tmp / (label + ".o"), tmp / label
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    cmd = [a for a in link_line(build) if not a.endswith(".o")]
    cmd.insert(1, obj)
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def compare(programs, args, tape):
    results = [subprocess.check_output([p, *args], input=tape) for p in programs]
    if results[0] != results[1]:
        a, b = results
        at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        context = a.rfind(b"case ", 0, at)
        raise ValueError(f"{args} at byte {at}, case {a[context:context+30]!r}: {a[at:at+80]!r} != {b[at:at+80]!r}")
    return results[0]


def check(stock, checked, samples, cc):
    names = subprocess.check_output(["nm", "-u", checked / "libavcodec/cbs_lcevc.o"], text=True)
    if {w.lstrip("_") for w in names.split() if w.lstrip("_").startswith("vive_lcss_")} != {"vive_"+r for r in ROOTS}:
        raise ValueError("missing LCEVC syntax in the registered codec object")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        builds = [(stock, "stock"), (checked, "checked")]
        progs = [probe(b, tmp, "desc-"+tag, cc) for b, tag in builds]
        tape, count = descriptor_inputs()
        out = compare(progs, [], tape)
        for field in (b"qm_coefficient_1[layer_idx]", b"surfaces_rle_only_flag[plane_idx][level_idx][layer_idx]",
                      b"conf_win_bottom_offset", b"sar_height", b"does not match inferred value"):
            if field not in out:
                raise ValueError(f"descriptor coverage missing {field!r}")
        print(f"{count} descriptor cases, {len(out)} equal bytes of cursor/field/diagnostic/write output", flush=True)
        media = [s.read_bytes() for s in samples]
        extension = bytes.fromhex("00 00 01 7a 01 60 12 00 d0 80")
        opaque = bytes.fromhex("00 00 01 78 01 f1 06 20 31 40 51 67 78 80")
        packets = [(0, b"\0\0\1" + KEY), (0, opaque), (0, extension), (1, b"\0\0\1" + KEY)]
        packets.extend((0, m) for m in media)
        traced = compare(progs, ["nal"], records(packets))
        for field in (b"reserved_payload_extension_data", b"custom_byte_size", b"payload_byte[i]", b"Invalid NAL unit type 31"):
            if field not in traced:
                raise ValueError(f"whole NAL coverage missing {field!r}")
        print(f"{len(packets)} traced full-NAL sessions produced {len(traced)} equal bytes", flush=True)
        progs = [client(b, tmp, tag, cc) for b, tag in builds]
        annex = [(0, b"\0\0\1" + KEY), (0, b"\0\0\1" + FILL), *((0, m) for m in media)]
        mutations = random.Random(23094)
        for packet in (KEY, FILL):
            for cut in range(len(packet)+1):
                annex.append((0, b"\0\0\1"+packet[:cut]))
            for _ in range(25):
                data = bytearray(packet)
                data[mutations.randrange(len(data))] ^= 1 << mutations.randrange(8)
                annex.append((0, b"\0\0\1"+data))
        for width in range(1, 5):
            annex.extend([(2,b""), (1,lvcc(width,[KEY,FILL])), (0,encoded([KEY,FILL],width))])
        rows = compare(progs, ["wire"], records(annex))
        if b"write 0 " not in rows or b"block " not in rows:
            raise ValueError("no decomposed, rewritten fragment")
        for options in ("", "=delete_filler=1", "=overscan_appropriate_flag=0",
                        "=video_format=2:video_full_range_flag=1:colour_primaries=1:transfer_characteristics=16:matrix_coefficients=9:chroma_sample_loc_type=2:delete_filler=1"):
            tape = records([(1,b"\0\0\1"+KEY), (0,b"\0\0\1"+FILL), (2,b""), *((1,m) for m in media)])
            if b"packet 0 " not in compare(progs, ["bsf", options], tape):
                raise ValueError("registered metadata filter wrote no packet")
        print(f"{len(annex)} public CBS fragment records and four LCEVC metadata sessions matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("samples", nargs="+", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples, a.cc)
