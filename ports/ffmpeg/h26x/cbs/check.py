"""Compare the libavcodec coded-bitstream primitives, rewrites, traces, and decoder FATE references."""
import argparse
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.build import ROOTS
from qoi_upstream_check import link_line


def probe(build, tmp, mode, cc):
    obj = tmp / (mode + ".o")
    exe = tmp / mode
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def imports(build):
    words = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h2645.o"], text=True).split()
    return {word.lstrip("_") for word in words if word.lstrip("_").startswith("vive_cbs_")}


def remux(program, codec, sample, filters, trace=False):
    cmd = [program, "-hide_banner", "-nostdin", "-v", "info" if trace else "error",
           "-f", codec, "-i", sample, "-map", "0:v:0", "-c:v", "copy"]
    if trace:
        cmd += ["-frames:v", "1"]
    if filters:
        cmd += ["-bsf:v", filters]
    run = subprocess.run([*cmd, "-f", codec, "pipe:1"], capture_output=True, check=True)
    fields = [m[1] for line in run.stderr.splitlines()
              if (m := re.match(rb"\[trace_headers @ [^\]]+\] (.*)", line))]
    return run.stdout, fields


def check(stock, checked, samples, cc):
    expected = {"vive_" + root for root in ROOTS}
    if imports(stock) or imports(checked) != expected:
        raise ValueError(f"common CBS object imports {imports(checked)}, expected {expected}")
    streams = (
        ("h264", samples / "h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3"),
        ("hevc", samples / "hevc-conformance/AMP_A_Samsung_4.bit", "hevc_metadata=aud=insert:sample_aspect_ratio=4/3"),
        ("vvc", samples / "vvc/Hierarchical.bit", "vvc_metadata=aud=insert"),
    )
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        clients = [probe(build, tmp, mode, cc) for build, mode in ((stock, "stock"), (checked, "checked"))]
        for section in ("codes", "slices", "fragments"):
            a, b = [subprocess.check_output([exe, section]) for exe in clients]
            if a != b or not a:
                at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{section} differs at byte {at}, lengths {len(a)} and {len(b)}")
            print(f"{section}: {len(a)} observation bytes match")
        for codec, sample, filters in streams:
            control, _ = remux(stock / "ffmpeg", codec, sample, None)
            orig, new = [remux(build / "ffmpeg", codec, sample, filters)[0] for build in (stock, checked)]
            if not orig or orig != new or orig == control:
                raise ValueError(f"{codec} metadata rewrite did not match its changed stock output")
            a, b = [remux(build / "ffmpeg", codec, sample, "trace_headers", trace=True) for build in (stock, checked)]
            if a != b or not any(b" = " in field for field in a[1]):
                raise ValueError(f"{codec} coded-bitstream trace differs")
            print(f"{codec}: {len(orig)} rewritten bytes and {len(a[1])} trace records match")
        specs = (("h264-conformance-aud_mw_e", ["-i", streams[0][1]]),
                 ("hevc-conformance-AMP_A_Samsung_4", ["-flags", "output_corrupt", "-i", streams[1][1]]),
                 ("vvc-output-ref", ["-c:v", "vvc", "-i", streams[2][1]]))
        for mode, build in (("stock", stock), ("checked", checked)):
            d = tmp / ("fate-" + mode)
            reports = d / "tests/data/fate"
            reports.mkdir(parents=True)
            for name, args in specs:
                run = shlex.join(["framecrc", *map(str, args)])
                subprocess.run([stock / "src/tests/fate-run.sh", "fate-" + name,
                                samples, "", build, run], cwd=d, check=True)
                if (reports / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
                    raise ValueError(f"incomplete FATE reference for {name}")
        print("three upstream decoder FATE references match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("samples", type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
