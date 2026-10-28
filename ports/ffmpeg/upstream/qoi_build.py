"""Build pinned FFmpeg with its standard QOI codec or the checked Vive codec."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
REPO = PORT.parents[1]
CORE = REPO / "core"
sys.path.insert(0, str(HERE))
from build import prepare
sys.path.insert(0, str(PORT))
from reference import CACHE, configure_args

OUT = CACHE / "vive-qoi-substitution"
ENTRIES = ["qoi_header", "qoi_info", "qoi_decode_frame", "qoi_encode_frame"]


def library(out, compiler, cc):
    out.mkdir(parents=True, exist_ok=True)
    objects = []
    for proc in ENTRIES:
        source, obj = out / f"{proc}.c", out / f"{proc}.o"
        with source.open("w") as f:
            subprocess.run([compiler, "export", PORT / "qoi.vive", proc, "vive_" + proc],
                           stdout=f, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", CORE / "runtime", "-c",
                        source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", out / "libvive_qoi.a", *objects], check=True)


def build(out, archive, mode, compiler, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src = out / ("src-" + mode)
    prepare(src, archive)
    flags = [*configure_args(), f"--cc={cc}"]
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    if mode == "vive":
        library(out / "link", compiler, cc)
        patch = HERE / "qoi.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, check=True)
        # FFmpeg's make rules do not list an externally supplied static archive.
        for name in ["qoidec.c", "qoienc.c"]:
            (src / "libavcodec" / name).touch()
        flags += ["--enable-version3", "--enable-libvive-qoi", f"--extra-cflags=-I{HERE}",
                  f"--extra-ldflags=-L{out / 'link'}"]
    target = out / mode
    target.mkdir(exist_ok=True)
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target / "ffmpeg"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--mode", choices=["stock", "vive", "both"], default="both")
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    p.add_argument("-j", type=int, default=min(os.cpu_count() or 1, 8))
    args = p.parse_args()
    for mode in (["stock", "vive"] if args.mode == "both" else [args.mode]):
        print(build(args.out.resolve(), args.archive.resolve(), mode,
                    args.native_c.resolve(), args.cc, args.j))


if __name__ == "__main__":
    main()
