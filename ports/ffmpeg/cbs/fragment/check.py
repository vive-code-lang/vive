"""Compare CBS row ownership, reference failures, discard order and both FFmpeg instances."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.fragment.build import ROOTS
from cbs.instances import format_name
from cbs.primitives.check import remux
from qoi_upstream_check import link_line


def probe(build, directory, fmt, cc):
    obj, exe = directory / "probe.o", directory / "probe"
    flags = ["-DPROBE_FORMAT"] if fmt else []
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", *flags, "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [item for item in link_line(build) if not item.endswith(".o")]
    args.insert(1, obj)
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe])


def run(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        for name in ("libavcodec", "libavformat"):
            fmt = name == "libavformat"
            roots = tuple(map(format_name, ROOTS)) if fmt else ROOTS
            defined = {"vive_" + root for root in roots}
            for build, required in ((stock, set()), (checked, defined)):
                imports = {s.lstrip("_") for s in subprocess.check_output(
                    ["nm", "-u", build / name / "cbs.o"], text=True).split()}
                if (imports & defined) != required:
                    raise ValueError(f"{build}/{name} did not select the expected workers")
            a, b = (probe(d, Path(temp), fmt, cc) for d in (stock, checked))
            if not a or a != b:
                left, right = a.splitlines(), b.splitlines()
                at = next((i for i, (x, y) in enumerate(zip(left, right)) if x != y), min(len(left), len(right)))
                raise ValueError(f"{name} differs at row {at}: {left[at:at+1]!r} != {right[at:at+1]!r}")
            print(f"{name}: {len(a)} snapshot, discard, allocation and finalizer observation bytes match")
    cases = [("h264", "h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3"),
             ("ivf", "av1/film_grain.ivf", "av1_metadata=td=remove:color_primaries=9")]
    for fmt, sample, bsf in cases:
        plain, _ = remux(stock / "ffmpeg", samples / sample, fmt, None)
        x, y = (remux(d / "ffmpeg", samples / sample, fmt, bsf)[0] for d in (stock, checked))
        if not x or x == plain or x != y:
            raise ValueError(f"{sample} fragment edits did not match changed stock output")
        print(f"{sample}: {len(x)} rewritten bytes match")
    x, y = (remux(d / "ffmpeg", samples / cases[1][1], "ivf", None, encrypt=True)[0] for d in (stock, checked))
    if x != y or b"tenc" not in x:
        raise ValueError("libavformat AV1 CENC fragment output differs")
    print(f"AV1 encrypted MP4: {len(x)} bytes match")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
