"""Qualify AVC parameter-set parsing, encoding, field traces and decoded frames."""
import argparse
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.avc_cbs_parameters.build import ROOTS
from h26x.avc_cbs_parameters.vectors import records
from h26x.cbs.check import remux
from qoi_upstream_check import link_line


def client(build, scratch, cc):
    obj, exe = scratch / "probe.o", scratch / "probe"
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [a for a in link_line(build) if not a.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def check(stock, checked, samples, cc):
    cases = records()
    tape = b"".join(struct.pack(">BBII", kind, opts, len(payload), limit) + payload
                    for kind, opts, payload, limit in cases)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        results = []
        roots = {"vive_" + name for name in ROOTS}
        for name, build in (("stock", stock), ("surface", checked)):
            imports = {s.lstrip("_") for s in subprocess.check_output(
                ["nm", "-u", build / "libavcodec/cbs_h264.o"], text=True).split()}
            if imports & roots != (roots if name == "surface" else set()):
                raise ValueError(f"{name} AVC parameter-set worker imports differ")
            results.append(subprocess.check_output([client(build, work, cc)], input=tape))
        if not results[0] or results[0] != results[1]:
            a, b = results
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(map(len, results)))
            raise ValueError(f"fields or callbacks differ at byte {i}: {a[i-45:i+45]!r}, {b[i-45:i+45]!r}")
        print(f"{len(cases)} NAL operations; {len(results[0])} field, cursor, state and writer bytes match")
        vectors = [
            ("h264-conformance-aud_mw_e", "AUD_MW_E.264"),
            ("h264-conformance-frext-frext01_jvc_d", "FRext/FREXT01_JVC_D.264"),
        ]
        for test, filename in vectors:
            sample = samples / "h264-conformance" / filename
            f = "h264_metadata=colour_primaries=9:transfer_characteristics=16:matrix_coefficients=9"
            control, _ = remux(stock / "ffmpeg", "h264", sample, None)
            a, b = (remux(d / "ffmpeg", "h264", sample, f)[0] for d in (stock, checked))
            if not a or a != b or a == control:
                raise ValueError(f"{filename}: metadata rewrite differs or did not change stock output")
            raw = work / (test + ".264")
            raw.write_bytes(b)
            x, y = (remux(d / "ffmpeg", "h264", raw, "trace_headers", trace=True)
                    for d in (stock, checked))
            if x != y or not any(b" = " in row for row in x[1]):
                raise ValueError(f"{filename}: header trace differs")
            fate = work / test
            reports = fate / "tests/data/fate"
            reports.mkdir(parents=True)
            subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + test, samples, "", checked,
                            shlex.join(["framecrc", "-i", str(raw)])], cwd=fate, check=True)
            if (reports / (test + ".rep")).read_text().split(":")[:2] != [test, "0"]:
                raise ValueError(f"incomplete FATE reference for {test}")
            print(f"{filename}: {len(a)} rewritten bytes, {len(x[1])} trace records and FATE frames match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
