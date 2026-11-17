"""Check HEVC CBS parameter fields, traces, rewritten streams and decoded pictures."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs_ps.build import ROOTS
from qoi_upstream_check import link_line

VECTORS = ("AMP_A_Samsung_4", "HRD_A_Fujitsu_3", "RPS_A_docomo_4",
           "QMATRIX_A_RExt_Sony_1", "WPP_A_ericsson_MAIN10_2")


def client(build, directory, cc):
    obj, exe = directory / "probe.o", directory / "probe"
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def records(paths):
    tape = bytearray()
    count = 0

    def add(mode, kind=0, data=b""):
        nonlocal count
        tape.extend(struct.pack(">BBI", mode, kind, len(data)))
        tape.extend(data)
        count += 1

    for idx, path in enumerate(paths):
        units = {}
        for nal in re.split(rb"\x00\x00+\x01", path.read_bytes()):
            if not nal:
                continue
            kind = (nal[0] >> 1) & 63
            if kind in (32, 33, 34):
                units.setdefault(kind, nal.rstrip(b"\x00").replace(b"\x00\x00\x03", b"\x00\x00"))
            if len(units) == 3:
                break
        if len(units) != 3:
            raise ValueError(f"{path.name} lacks parameter sets")
        add(4)
        for kind in (32, 33, 34):
            data = units[kind]
            for cut in sorted({0, 1, 2, 3, len(data)//4, len(data)//2, len(data)-1}):
                add(0, kind, data[:cut])
            add(1, kind, data)
        if idx == 0:
            for mode in (2, 3):
                add(4)
                for kind in (32, 33, 34):
                    add(mode, kind, units[kind])
    return tape, count


def remux(exe, path, edited):
    args = [exe, "-hide_banner", "-nostdin", "-v", "error", "-f", "hevc", "-i", path, "-map", "0:v", "-c:v", "copy"]
    if edited:
        args += ["-bsf:v", "hevc_metadata=aud=insert:sample_aspect_ratio=4/3"]
    return subprocess.run([*args, "-f", "hevc", "pipe:1"], capture_output=True)


def fate(build, directory, samples, path, name):
    (directory / "tests/data/fate").mkdir(parents=True, exist_ok=True)
    reference = build / "src/tests/ref/fate" / name
    # This edit sets the sample aspect ratio to 4/3. All timestamps,
    # dimensions, frame sizes and decoded checksums come from upstream FATE.
    edited_reference = directory / (name + ".ref")
    contents, replacements = re.subn(rb"(?m)^#sar 0: [^\n]*$", b"#sar 0: 4/3", reference.read_bytes())
    if replacements != 1:
        raise ValueError(f"{name} lacks an unambiguous sample aspect ratio")
    edited_reference.write_bytes(contents)
    subprocess.run([build / "src/tests/fate-run.sh", "fate-" + name, samples, "", build,
                    shlex.join(["framecrc", "-flags", "output_corrupt", "-i", str(path)]),
                    "diff", edited_reference],
                   cwd=directory, check=True)
    if (directory / "tests/data/fate" / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
        raise ValueError(f"{name} FATE reference is incomplete")


def check(stock, checked, samples, cc, all_samples, rewrite_reference=None):
    roots = {"vive_" + n for n in ROOTS}
    for build, required in ((stock, set()), (checked, roots)):
        imports = {w.lstrip("_") for w in subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h265.o"],
                                                                   text=True).split()}
        if (imports & roots) != required:
            raise ValueError(f"{build} selected unexpected HEVC parameter set workers")
    vectors = [samples / "hevc-conformance" / (v + ".bit") for v in VECTORS]
    tape, count = records(vectors)
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        a, b = (subprocess.check_output([client(build, d, cc)], input=tape) for build in (stock, checked))
        if not a or a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise ValueError(f"parameter field observations differ at {at}: {a[max(0,at-40):at+120]!r} != {b[max(0,at-40):at+120]!r}")
        for typ in (32, 33, 34):
            start = a.index(f"mode {typ} 2\n".encode())
            end = a.index(b"roundtrip ", start)
            if not a[end:].startswith(f"roundtrip {typ} 0\n".encode()) or f"write {typ} 65536 0 ".encode() not in a[start:end]:
                raise ValueError(f"synthetic HEVC type {typ} did not roundtrip")
        print(f"{count} stateful records, {len(a)} identical trace, cursor, diagnostic and bitstream bytes")
        for path in vectors:
            reference = remux(stock / "ffmpeg", path, False)
            x, y = (remux(build / "ffmpeg", path, True) for build in (rewrite_reference or stock, checked))
            for r in (reference, x, y):
                r.check_returncode()
            if not x.stdout or x.stdout != y.stdout or x.stdout == reference.stdout:
                raise ValueError(f"{path.name} metadata rewrite mismatch")
            edited = d / (path.stem + ".hevc")
            edited.write_bytes(y.stdout)
            name = "hevc-conformance-" + path.stem
            fate(checked, d / "surface", samples, edited, name)
            print(f"{path.name}: {len(y.stdout)} rewritten bytes and the upstream frame reference match")
    if all_samples:
        files = sorted(f for f in (samples / "hevc-conformance").iterdir() if f.suffix in (".bit", ".bin"))
        def compare(path):
            x, y = (remux(build / "ffmpeg", path, True) for build in (rewrite_reference or stock, checked))
            if x.returncode != y.returncode or x.stdout != y.stdout:
                raise ValueError(f"{path.name}: complete rewrite mismatch ({x.returncode}, {y.returncode})")
            return bool(x.stdout), x.returncode == 0
        with ThreadPoolExecutor(max_workers=os.cpu_count()) as pool:
            results = list(pool.map(compare, files))
        print(f"{len(files)} conformance inputs matched stock complete stream edits: "
              f"{sum(row[0] for row in results)} produced packets, {sum(row[1] for row in results)} successful exits")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--all-samples", action="store_true")
    p.add_argument("--rewrite-reference", type=Path, help="native FFmpeg with the same container and metadata fixes")
    args = p.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc, args.all_samples,
          args.rewrite_reference.resolve() if args.rewrite_reference else None)
