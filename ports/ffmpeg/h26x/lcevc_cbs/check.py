"""Compare LCEVC CBS fragments, metadata filters and block ownership against FFmpeg 8.1.1."""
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
from h26x.lcevc_cbs.build import ROOTS
from qoi_upstream_check import link_line

KEY = bytes.fromhex("7a 01 81 02 00 00 03 00 26 aa 80")
FILL = bytes.fromhex("78 01 26 aa 80")


def client(build, tmp, mode, cc, objects=()):
    obj, exe = tmp / (mode + ".o"), tmp / mode
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "client.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args[1:1] = [obj, *objects]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def records(items):
    return b"".join(struct.pack(">BI", kind, len(data)) + data for kind, data in items)


def encoded(nals, width):
    return b"".join(len(nal).to_bytes(width, "big") + nal for nal in nals)


def lvcc(width, nals):
    header = bytearray(15)
    header[0] = 1
    header[4] = (width - 1) << 6
    header[14] = 1
    return bytes(header) + bytes([29]) + struct.pack(">H", len(nals)) + encoded(nals, 2)


def check(stock, checked, samples, cc):
    names = subprocess.check_output(["nm", "-u", checked / "libavcodec/cbs_lcevc.o"], text=True)
    actual = {w.lstrip("_") for w in names.split() if w.lstrip("_").startswith("vive_lcbs_")}
    if actual != {"vive_" + root for root in ROOTS}:
        raise ValueError(f"unexpected registered LCEVC roots: {actual}")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        programs = [client(build, tmp, mode, cc) for build, mode in ((stock, "stock"), (checked, "checked"))]

        def compare(argv, tape):
            a, b = [subprocess.check_output([exe, *argv], input=tape) for exe in programs]
            if a != b:
                at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{argv} differs at {at}: {a[at:at+70]!r}, {b[at:at+70]!r}")
            return a

        rows = [subprocess.check_output([exe, "blocks", str(i)]) for i, exe in enumerate(programs)]
        if rows[0] != rows[1] or not rows[0]:
            raise ValueError("LCEVC block list, iteration, or reference lifetime differs")
        relative = Path("libavcodec/cbs_lcevc.c")
        native = tmp / "native" / relative
        native.parent.mkdir(parents=True)
        source = (stock / "src").resolve()
        native.write_bytes((source / relative).read_bytes())
        subprocess.run(["git", "apply", HERE / "native-block-ownership.patch"], cwd=tmp / "native",
                       env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)}, check=True)
        obj = tmp / "corrected.o"
        subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", source, "-I", source / "libavcodec",
                        "-c", native, "-o", obj], check=True)
        reference = client(stock, tmp, "corrected-native", cc, (obj,))
        if subprocess.check_output([reference, "blocks", "1"]) != rows[1]:
            raise ValueError("Surface and corrected native block ownership differ")
        print("append preserves the guard row and removal releases the extension reference in both corrected builds")
        annexb = [(0, b"\0\0\1" + KEY), (0, b"\0\0\1" + FILL), (2, b"")]
        annexb += [(0, sample.read_bytes()) for sample in samples]
        first = compare(["wire"], records(annexb))
        if b"write 0 " not in first or b"block " not in first:
            raise ValueError("no decomposed, rewritten LCEVC sample")
        calls = len(annexb)
        randoms = random.Random(2645)
        for width in range(1, 5):
            header = lvcc(width, [KEY, FILL])
            packet = encoded([KEY, FILL], width)
            inputs = [(1, header), (0, packet), (2, b"")]
            for i in range(len(header) + 1):
                inputs.extend(((1, header[:i]), (0, packet)))
            for i in range(64):
                changed = bytearray(header)
                changed[randoms.randrange(len(changed))] ^= 1 << randoms.randrange(8)
                inputs.extend(((1, changed), (0, packet), (0, packet[:i % len(packet)])))
            compare(["wire"], records(inputs))
            calls += len(inputs)
        filters = ("", "=delete_filler=1", "=overscan_appropriate_flag=0",
                   "=video_format=2:video_full_range_flag=1:colour_primaries=1:transfer_characteristics=16:"
                   "matrix_coefficients=9:chroma_sample_loc_type=2:delete_filler=1")
        for options in filters:
            tape = [(1, b"\0\0\1" + KEY), (0, b"\0\0\1" + FILL),
                    (0, bytes.fromhex("0000017a01c680")), (2, b""), (1, b"\0\0\1" + KEY)]
            tape += [(1, sample.read_bytes()) for sample in samples]
            out = compare(["bsf", options], records(tape))
            if b"packet 0 " not in out:
                raise ValueError(f"no output from registered filter options {options}")
        print(f"{calls} LVCC/Annex B calls, {len(filters)} registered BSF sessions and block lifetimes verified")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("samples", nargs="*", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples, args.cc)
