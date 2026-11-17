"""Compare CBS I/O state, nested error handling, registered bitstream filters and the MP4 CBS reader."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.instances import format_name
from cbs.io.build import READ_ONLY, ROOTS
from cbs.primitives.check import remux
from qoi_upstream_check import link_line


def probe(build, tmp, cc, format_instance):
    obj, exe = tmp / "probe.o", tmp / "probe"
    flags = ["-DTEST_FORMAT"] if format_instance else []
    subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [word for word in link_line(build) if not word.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe])


def imports(obj):
    return {w.lstrip("_") for w in subprocess.check_output(["nm", "-u", obj], text=True).split()
            if w.lstrip("_").startswith(("vive_cbs_io_", "vive_lavf_cbs_io_"))}


def check(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as tmp:
        for obj, names, format_instance in (("libavcodec/cbs.o", ROOTS, False),
                                            ("libavformat/cbs.o", tuple(map(format_name, READ_ONLY)), True)):
            if imports(stock / obj) or imports(checked / obj) != {"vive_" + n for n in names}:
                raise ValueError(f"{obj} imports {imports(checked / obj)}")
            a, b = (probe(build, Path(tmp), cc, format_instance) for build in (stock, checked))
            if not a or a != b:
                left, right = a.splitlines(), b.splitlines()
                at = next((n for n, (x, y) in enumerate(zip(left, right)) if x != y), min(len(left), len(right)))
                raise ValueError(f"{obj} differs at line {at}: {left[at:at+1]} vs {right[at:at+1]}")
            print(f"{obj}: {a.count(b'input ')} input histories, {a.count(b'output ')} output histories, "
                  f"{a.count(b'open ')} registered context cases, {len(a)} observed bytes match")
    streams = (("h264", "h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3"),
               ("ivf", "av1/film_grain.ivf", "av1_metadata=color_primaries=9:transfer_characteristics=16:matrix_coefficients=9"),
               ("ivf", "vp9-test-vectors/vp90-2-05-resize.ivf", "vp9_metadata=color_space=bt709:color_range=pc"))
    for fmt, sample, settings in streams:
        src = samples / sample
        plain, _ = remux(stock / "ffmpeg", src, fmt, None)
        a, b = (remux(build / "ffmpeg", src, fmt, settings)[0] for build in (stock, checked))
        if not a or a == plain or a != b:
            raise ValueError(f"rewrite mismatch for {sample}")
        print(f"{sample}: {len(a)} rewritten bytes match")
    src = samples / streams[1][1]
    a, b = (remux(build / "ffmpeg", src, "ivf", None, encrypt=True)[0] for build in (stock, checked))
    if a != b or b"tenc" not in a:
        raise ValueError("the encrypted MP4 output differs or is missing its track encryption")
    print(f"AV1 encrypted MP4 through the private CBS reader: {len(a)} bytes match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
