"""Compare registered CBS content ownership in libavcodec and libavformat."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.content.build import FORMAT_ROOTS, ROOTS
from cbs.primitives.check import remux
from qoi_upstream_check import link_line


def observations(build, scope, tmp, cc, checked, injected):
    source = scope + "/cbs.c"
    obj = scope + "/cbs.o"
    link = [arg for arg in link_line(build) if not arg.endswith(".o")]
    probe, exe = tmp / "probe.o", tmp / "probe"
    flags = ["-DFORMAT_INSTANCE"] if scope == "libavformat" else []
    if checked:
        flags.extend(("-DCHECKED_CONTENT", "-I", HERE, "-I", HERE.parent))
    subprocess.run([cc, "-O2", "-std=c11", *flags, "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", probe], check=True)
    extra = []
    if injected:
        # Fail the second retain inside the actual CBS unit, after the first succeeded.
        cmd = subprocess.check_output(["make", "-snW", "src/" + source, "V=1", obj],
                                      cwd=build, text=True)
        compile_cmd, = (shlex.split(line) for line in cmd.splitlines() if f" -o {obj} " in line)
        copy = tmp / "fail-ref.o"
        compile_cmd[compile_cmd.index("-o") + 1] = str(copy)
        if "-MF" in compile_cmd:
            compile_cmd[compile_cmd.index("-MF") + 1] = str(tmp / "fail-ref.d")
        compile_cmd.insert(1, "-Dav_buffer_ref=probe_buffer_ref")
        subprocess.run(compile_cmd, cwd=build, check=True)
        extra.append(copy)
    link[1:1] = [probe, *extra]
    link[link.index("-o") + 1] = exe
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([exe, *(["injected"] if injected else [])])


def check(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for scope, roots in (("libavcodec", ROOTS), ("libavformat", FORMAT_ROOTS)):
            for build, active in ((stock, False), (checked, True)):
                undefined = subprocess.check_output(["nm", "-u", build / scope / "cbs.o"], text=True)
                actual = {s.lstrip("_") for s in undefined.split() if "cbs_content_" in s}
                if actual != ({"vive_" + name for name in roots} if active else set()):
                    raise ValueError(f"unexpected {scope} CBS content roots: {actual}")
            for injected in (False, True):
                a, b = (observations(build, scope, tmp, cc, active, injected)
                        for build, active in ((stock, False), (checked, True)))
                if not a or a != b:
                    raise ValueError(f"{scope} ownership observations differ")
                print(f"{scope} {'retained-reference refusal' if injected else 'registered objects'}: "
                      f"{len(a.splitlines())} ownership observations match")

    for fmt, sample, bsf, encrypt in (
        ("h264", "h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3", False),
        ("ivf", "av1/film_grain.ivf", None, True),
    ):
        outputs = [remux(d / "ffmpeg", samples / sample, fmt, bsf, encrypt=encrypt)[0] for d in (stock, checked)]
        if not outputs[0] or outputs[0] != outputs[1]:
            raise ValueError(f"{sample} differs")
        if encrypt and b"tenc" not in outputs[0]:
            raise ValueError("AV1 CENC mux did not declare track encryption")
        if bsf and outputs[0] == remux(stock / "ffmpeg", samples / sample, fmt, None)[0]:
            raise ValueError("metadata rewrite left the stock stream unchanged")
        print(f"{sample}: {len(outputs[0])} {'encrypted MP4' if encrypt else 'rewritten'} bytes match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
