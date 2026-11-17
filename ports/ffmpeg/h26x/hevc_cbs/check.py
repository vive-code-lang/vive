"""Compare the registered HEVC CBS callbacks, edits, traces and decoded pictures."""
import argparse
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
from h26x.hevc_cbs.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def compile_options(build):
    options = (build / "ffbuild/config.mak").read_text().splitlines()
    config = next(line.partition("=")[2] for line in options if line.startswith("FFMPEG_CONFIGURATION="))
    return [flag for item in shlex.split(config) if item.startswith("--extra-cflags=")
            for flag in shlex.split(item.partition("=")[2])]


def client(build, out, name, cc):
    src = (build / "src").resolve()
    clientobj, callbacks = out / (name + ".o"), out / (name + "-callbacks.o")
    common = [cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", src, *compile_options(build)]
    subprocess.run([*common, "-c", HERE / "probe.c", "-o", clientobj], check=True)
    subprocess.run([*common, "-Dav_buffer_ref=probe_payload_ref", "-Dff_cbs_make_unit_refcounted=probe_parameter_ref",
                    "-c", src / "libavcodec/cbs_h265.c", "-o", callbacks], check=True)
    args = [item for item in link_line(build) if not item.endswith(".o")]
    args[1:1] = [clientobj, callbacks]
    exe = out / name
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def corpus(paths):
    records = []

    def add(kind, payload, mode=0):
        records.append(struct.pack(">BBI", mode, kind, len(payload)) + payload)

    for path in paths:
        add(0, b"", 4)
        stream = path.read_bytes()
        nals = [nal.rstrip(b"\x00").replace(b"\x00\x00\x03", b"\x00\x00")
                for nal in re.split(rb"\x00\x00+\x01", stream)[1:19]]
        for data in nals:
            kind = (data[0] >> 1) & 63
            add(kind, data, 1)
            if kind <= 21:
                add(kind, data, 2)
            elif 32 <= kind <= 34:
                add(kind, data, 3)
            add(kind, data[:2])
            add(kind, data[:-1])
        for kind in range(64):
            payload = bytes([kind << 1, 1, 0x80])
            add(kind, payload)
            add(kind, payload, 5)
            if 10 <= kind <= 15 or 41 <= kind:
                add(kind, payload, 6)
    return b"".join(records), len(records)


def compare(stock, checked, samples, cc):
    vectors = [samples / "hevc-conformance" / (name + ".bit") for name in
               ("AMP_A_Samsung_4", "TILES_A_Cisco_2", "WPP_A_ericsson_MAIN10_2")]
    tape, calls = corpus(vectors)
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        exes = [client(b, d, n, cc) for b, n in ((stock, "stock"), (checked, "checked"))]
        for mode in ("discards", "units"):
            a, b = [subprocess.check_output([x, mode], input=tape if mode == "units" else b"") for x in exes]
            if not a or a != b:
                at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{mode} differs at {at}: {a[max(0,at-20):at+65]!r} != {b[max(0,at-20):at+65]!r}")
            print(f"{mode}: {len(a)} observation bytes match")
        print(f"{calls} stateful unit records and 5,200 discard combinations")
        filters = "hevc_metadata=aud=insert:sample_aspect_ratio=4/3"
        for path in vectors:
            native, _ = remux(stock / "ffmpeg", "hevc", path, None)
            x, y = [remux(b / "ffmpeg", "hevc", path, filters)[0] for b in (stock, checked)]
            if not x or x != y or x == native:
                raise ValueError(f"{path.name} metadata edits differ")
            t, u = [remux(b / "ffmpeg", "hevc", path, "trace_headers", trace=True) for b in (stock, checked)]
            if t != u or not any(b" = " in line for line in t[1]):
                raise ValueError(f"{path.name} bit trace differs")
            name = "hevc-conformance-" + path.stem
            for idx, b in enumerate((stock, checked)):
                base = d / f"fate-{idx}"
                reports = base / "tests/data/fate"
                reports.mkdir(exist_ok=True, parents=True)
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name, samples, "", b,
                                shlex.join(["framecrc", "-flags", "output_corrupt", "-i", str(path)])],
                               cwd=base, check=True)
                if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                    raise ValueError(f"{name} FATE reference is incomplete")
            print(f"{path.name}: {len(x)} rewritten bytes, {len(t[1])} trace records and FATE pictures match")


def verify_imports(build, roots, checked):
    expected = {"vive_" + name for name in roots}
    obj = build / "libavcodec/cbs_h265.o"
    imports = {word.lstrip("_") for word in subprocess.check_output(["nm", "-u", obj], text=True).split()}
    if (imports & expected) != (expected if checked else set()):
        raise ValueError(f"unexpected HEVC CBS linkage in {obj}")


def run(stock, checked, samples, cc):
    verify_imports(stock, ROOTS, False)
    verify_imports(checked, ROOTS, True)
    compare(stock, checked, samples, cc)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
