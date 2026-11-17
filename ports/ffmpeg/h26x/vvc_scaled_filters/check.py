"""Check all registered VVC scaled prediction filters and decoded RPR frames."""
import argparse
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.hevc_cbs.check import compile_options
from h26x.tests.vvc_conformance import decoded_references
from qoi_upstream_check import link_line


def probe(build, work, name, cc):
    obj = work / (name + ".o")
    subprocess.run([cc, "-O2", "-std=c11", "-I", build, "-I", build / "src", "-c", HERE / "probe.c", "-o", obj], check=True)
    link = [word for word in link_line(build) if not word.endswith(".o")]
    link.insert(1, obj)
    out = work / name
    link[link.index("-o") + 1] = out
    subprocess.run(link, cwd=build, check=True)
    return out


def instrumented_decoder(build, work, cc):
    obj = work / "trace_calls.o"
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    *compile_options(build), "-c", HERE / "trace_calls.c", "-o", obj], check=True)
    args = link_line(build)
    args.insert(1, obj)
    exe = work / "ffmpeg-traced"
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def check(original, native, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for name, build in (("original", original), ("native", native), ("surface", checked)):
            exe = probe(build, work, name, cc)
            report = subprocess.check_output([exe, "original"] if name == "original" else [exe], text=True)
            print(name, report, end="", flush=True)
        traced = instrumented_decoder(checked, work, cc)
        frame_args = ["-nostdin", "-v", "error", "-xerror", "-cpuflags", "0", "-threads", "1", "-i"]
        for name in ("vvc/rpr-weighted-pred.vvc", "vvc-conformance/RPR_A_4.bit"):
            cmd = [*frame_args, samples / name, "-map", "0:v:0", "-f", "framecrc", "pipe:1"]
            result = subprocess.run([traced, *cmd], capture_output=True, check=True)
            normal = subprocess.check_output([checked / "ffmpeg", *cmd])
            native_frames = subprocess.check_output([native / "ffmpeg", *cmd])
            frames = [line for line in normal.splitlines() if not line.startswith(b"#")]
            match = re.search(rb"VVC scaled calls (\d+) (\d+) (\d+)", result.stderr)
            if not frames or normal != native_frames or normal != result.stdout or not match:
                raise ValueError(f"{name}: decoded frames or registered RPR trace differs")
            if "weighted" in name:
                fate = (HERE / "weighted.framecrc").read_bytes().splitlines()
                actual = [row for row in normal.splitlines() if not row.startswith(b"#software:")]
                if actual != fate:
                    raise ValueError("weighted RPR differs from the FFmpeg FATE reference")
            calls = tuple(map(int, match.groups()))
            if not sum(calls) or ("weighted" in name and not calls[2]):
                raise ValueError(f"{name}: required scaled prediction did not execute: {calls}")
            print(f"{name}: {len(frames)} matching native frames, signed/unweighted/weighted Surface calls {calls}")
        decoded_references(checked, samples, work)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = p.parse_args()
    check(args.stock.resolve(), args.corrected_native.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
