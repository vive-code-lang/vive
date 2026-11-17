"""Verify the optional LCEVC frame allocator, deferred processing and SDK-decoded public streams."""
import argparse
import filecmp
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.lcevc_decode_frames.build import ROOTS
from h26x.tests.lcevc_sdk import seeded_cli
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def probes(build, work, sample):
    rel = Path("libavcodec/decode.c")
    fixture = registered_object(build, rel, HERE / "probe.c", work / "client.o")
    obj = registered_object(build, rel, build / "src" / rel, work / "decode.o",
                            "-Dav_mallocz=lcdf_test_mallocz", "-Dav_frame_alloc=lcdf_test_frame_alloc",
                            "-Dff_lcevc_alloc=lcdf_test_open")
    args = [arg for arg in link_line(build) if not arg.endswith(".o")]
    exe = work / "probe"
    args[1:1] = [fixture, obj]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return subprocess.check_output([exe, sample], text=True)


def imports(build):
    words = subprocess.check_output(["nm", "-u", build / "libavcodec/decode.o"], text=True).split()
    return {w.lstrip("_") for w in words if w.lstrip("_").startswith("vive_lcdf_")}


def command(exe, src, export, decoder, muxer):
    flags = ["-export_side_data", "+enhancements"] if export else []
    if decoder:
        flags += ["-c:v", decoder]
    return [exe, "-hide_banner", "-loglevel", "error", "-copyts", "-itsoffset", "10",
            "-threads", "1", *flags, "-i", src, "-map", "0:v:0", "-c:v", "rawvideo",
            "-threads:v", "1", "-fps_mode", "passthrough", "-f", muxer, "-"]


def compare_planes(programs, work, src, export=False, decoder=None):
    paths = [work / "native.yuv", work / "surface.yuv"]
    for program, path in zip(programs, paths):
        with path.open("wb") as out:
            subprocess.run(command(program, src, export, decoder, "rawvideo"), stdout=out,
                           stderr=subprocess.PIPE, check=True)
    if not paths[0].stat().st_size or not filecmp.cmp(*paths, shallow=False):
        raise ValueError(f"raw decoded planes differ for {src.name}")
    return paths[0].stat().st_size


def decode(exe, src, export, decoder=None):
    result = subprocess.run(command(exe, src, export, decoder, "framecrc"), capture_output=True, check=True)
    rows = re.findall(rb"^0,.*$", result.stdout, re.MULTILINE)
    dimensions = re.search(rb"^#dimensions 0:\s+(\d+)x(\d+)", result.stdout, re.MULTILINE)
    if not rows or not dimensions:
        raise ValueError(f"no decoded video for {src}: {result.stderr[-512:]}")
    return result.stdout, tuple(map(int, dimensions.groups())), len(rows)


def check(stock, checked, samples, plain=None, planes=False):
    if imports(stock) or imports(checked) != {"vive_" + n for n in ROOTS}:
        raise ValueError(f"unexpected decode.o frame workers {imports(checked)}")
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        for src in sorted(samples.glob("*.lcevc")):
            a, b = (probes(build, work, src) for build in (stock, checked))
            if not a or a != b or "post=0x0 flags=0/0" not in b or "flags=1/1" not in b:
                raise ValueError(f"frame histories differ for {src}\n{a}\n{b}")
            print(f"{src.name}: {len(b.splitlines())} open, allocation, refusal, geometry, retry and worker/context observations match")
        programs = [seeded_cli(build, work, name) for build, name in ((stock, "stock"), (checked, "checked"))]
        for src in sorted(samples.glob("*.ts")):
            variants = []
            for export in (False, True):
                x, y = (decode(program, src, export) for program in programs)
                if x != y:
                    raise ValueError(f"frame checksums differ for {src.name}, export={export}")
                variants.append(x)
            enhanced, base = variants
            route = "SDK enhanced" if enhanced[1] != base[1] else "base stream"
            if planes:
                n = compare_planes(programs, work, src)
                print(f"{src.name}: {n} matching raw plane bytes")
            print(f"{src.name}: {enhanced[2]} frames at {enhanced[1]} ({route}), exported base {base[1]}")
    if plain is not None:
        if imports(plain):
            raise ValueError("SDK-disabled decode.o still reaches a frame worker")
        sample = next(samples.glob("L_H264_*_dd.ts"))
        base = decode(stock / "ffmpeg", sample, True)
        if decode(plain / "ffmpeg", sample, False) != base:
            raise ValueError("SDK-disabled decode differed from the exported base stream")
        print(f"SDK disabled: zero frame-provider imports and {base[2]} matching base frame CRCs")
    return 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "checked", "samples"):
        p.add_argument(arg, type=Path)
    p.add_argument("--without-sdk-build", type=Path, help="a build enabling the provider without the optional SDK")
    p.add_argument("--planes", action="store_true", help="also compare full decoded rawvideo bytes")
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.without_sdk_build, a.planes)
