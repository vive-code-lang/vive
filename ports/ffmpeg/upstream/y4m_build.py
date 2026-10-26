"""Build the stock and Vive YUV4MPEG2 formats in pinned FFmpeg and ffprobe."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(HERE))
from build import prepare
sys.path.insert(0, str(PORT))
from reference import CACHE, configure_args

OUT = CACHE / "vive-y4m-substitution"
ENTRIES = ("select", "size", "packet", "seek", "plane", "write_header", "write_frame", "range")


def ffmpeg_link(build):
    """Ask the original build for its driver, library order and system dependencies."""
    lines = subprocess.check_output(
        ["make", "-snW", "libavformat/libavformat.a", "V=1", "ffmpeg_g"],
        cwd=build, text=True).splitlines()
    link, = [shlex.split(line) for line in lines if " -o ffmpeg_g " in line]
    return link


def library(link, native_c, cc):
    link.mkdir(exist_ok=True)
    objects = []
    for suffix in ENTRIES:
        name = "y4m_" + suffix
        source, obj = link / (name + ".c"), link / (name + ".o")
        with source.open("w") as output:
            subprocess.run([native_c, "export", PORT / "y4m.vive", name, "vive_" + name],
                           stdout=output, check=True)
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", CORE / "runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", link / "libvive_y4m.a", *objects], check=True)


def build(out, archive, mode, native_c, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src = out / ("src-stock" if mode == "stock" else "src-vive")
    target = out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    flags = [*configure_args(), f"--cc={cc}"]
    stock = out / "stock/ffmpeg"
    if mode != "stock" and stock.exists():
        # New media ports can expand reference.py between two builds. Reuse
        # the built control's options so this comparison changes only Vive.
        version = subprocess.check_output([stock, "-version"], text=True, stderr=subprocess.DEVNULL)
        config = next(line for line in version.splitlines() if line.startswith("configuration: "))
        flags = shlex.split(config.removeprefix("configuration: "))
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if mode != "stock":
        patch = HERE / "y4m.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
    if mode == "vive":
        link = out / "link"
        library(link, native_c, cc)
        # FFmpeg doesn't track an external archive as a make prerequisite.
        for unit in ("yuv4mpegdec.c", "yuv4mpegenc.c"):
            (src / "libavformat" / unit).touch()
        flags += ["--enable-version3", "--enable-libvive-y4m", f"--extra-cflags=-I{HERE}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    parser.add_argument("--mode", choices=("stock", "vive", "both", "patched-default"), default="both")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", type=int, default=min(os.cpu_count() or 1, 8))
    args = parser.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode,
                    args.native_c.resolve(), args.cc, args.j))
