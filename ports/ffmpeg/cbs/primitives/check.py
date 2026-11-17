"""Compare both CBS build profiles, real metadata rewrites, and bit trace records."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.primitives.build import FIELDS, ROOTS
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def probe(build, work, prefix, cc):
    obj = work / "probe.o"
    exe = work / "probe"
    options = ["-DPROBE_FORMAT"] if prefix == "libavformat" else []
    subprocess.run([cc, "-O2", "-std=c11", *options, "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [x for x in link_line(build) if not x.endswith(".o")]
    args[1:1] = [obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe])


def imports(obj):
    words = subprocess.check_output(["nm", "-u", obj], text=True).split()
    return {x.lstrip("_") for x in words if x.lstrip("_").startswith(("vive_cbs_scalar_", "vive_cbs_trace_"))}


def remux(exe, source, fmt, bsf, *, trace=False, encrypt=False):
    args = [exe, "-hide_banner", "-nostats", "-loglevel", "info" if trace else "error",
            "-f", fmt, "-i", source, "-map", "0:v:0", "-c:v", "copy",
            "-frames:v", "1" if trace else "3", "-fflags", "+bitexact"]
    if bsf:
        args += ["-bsf:v", bsf]
    if encrypt:
        # The MP4 CENC writer uses the libavformat CBS instance to find AV1
        # subsample boundaries. Bit-exact mode fixes its initial test IV.
        args += ["-movflags", "empty_moov+frag_keyframe+default_base_moof",
                 "-encryption_scheme", "cenc-aes-ctr", "-encryption_key", "00" * 16,
                 "-encryption_kid", "01" * 16]
    r = subprocess.run([*args, "-f", "mp4" if encrypt else fmt, "pipe:1"], capture_output=True, check=True)
    records = [m[1] for line in r.stderr.splitlines()
               if (m := re.match(rb"\[trace_headers @ [^\]]+\] (.*)", line))]
    return r.stdout, records


def run(stock, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for prefix, roots in (("libavcodec", ROOTS), ("libavformat", FIELDS[:1])):
            old, obj = stock / prefix / "cbs.o", checked / prefix / "cbs.o"
            if imports(old) or imports(obj) != {"vive_" + n for n in roots}:
                raise ValueError(f"unexpected {prefix} CBS imports: {imports(obj)}")
            a, b = (probe(d, work, prefix, cc) for d in (stock, checked))
            if not a or a != b:
                at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
                raise ValueError(f"{prefix} observations differ at byte {at}")
            print(f"{prefix}: {len(a)} cursor, result, trace, diagnostic and buffer observation bytes match")
        write_only = work / "write-only.o"
        source = Path("libavcodec/cbs.c")
        registered_object(checked, source, checked / "src" / source, write_only, "-DCBS_PREFIX=write_only",
                          "-DCBS_READ=0", "-DCBS_WRITE=1", "-DCBS_TRACE=0")
        if imports(write_only) != {"vive_cbs_scalar_write"}:
            raise ValueError("write-only CBS retained an unexpected worker")
    cases = (("h264", "h264-conformance/AUD_MW_E.264", "h264_metadata=aud=remove:sample_aspect_ratio=4/3"),
             ("ivf", "av1/film_grain.ivf", "av1_metadata=color_primaries=9:transfer_characteristics=16:matrix_coefficients=9"),
             ("ivf", "vp9-test-vectors/vp90-2-05-resize.ivf", "vp9_metadata=color_space=bt709:color_range=pc"))
    for fmt, filename, filters in cases:
        path = samples / filename
        plain, _ = remux(stock / "ffmpeg", path, fmt, None)
        a, b = (remux(d / "ffmpeg", path, fmt, filters)[0] for d in (stock, checked))
        if not a or a != b or a == plain:
            raise ValueError(f"metadata rewrite did not match a changed stock output for {filename}")
        x, y = (remux(d / "ffmpeg", path, fmt, "trace_headers", trace=True) for d in (stock, checked))
        if x != y or not any(b" = " in line for line in x[1]):
            raise ValueError(f"trace differs for {filename}")
        print(f"{filename}: {len(a)} rewritten bytes and {len(x[1])} trace records match")
    a, b = (remux(d / "ffmpeg", samples / cases[1][1], "ivf", None, encrypt=True)[0] for d in (stock, checked))
    if a != b or b"tenc" not in a:
        raise ValueError("AV1 encrypted MP4 differs or did not set up track encryption")
    print(f"AV1 encrypted MP4: {len(a)} bytes match")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        cli.add_argument(arg, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    run(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.cc)
