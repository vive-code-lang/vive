"""Build an FFmpeg H.264 decoder with checked ordinary spatial predictors."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare
from h264_idct_build import FLAGS
OUT = CACHE / "h264-pred-spatial"
ENTRIES = ("h264_pred_square", "h264_pred_direction4", "h264_pred_chroma", "h264_pred_luma8", "h264_pred_add",
           "h264_pred_add_group")


def library(link, native, cc):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for name in ENTRIES:
        source = link / (name + ".c")
        with source.open("w") as f:
            subprocess.run([native, "export", HERE.parent / "h264_pred.vive", name, "vive_" + name],
                           check=True, stdout=f)
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", REPO / "core/runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_h264_pred.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(out, archive, native, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out / "src-vive", out / "vive", out / "link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    patch = HERE / "h264_pred.patch"
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                      env=env, capture_output=True).returncode:
        subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
    library(link, native, cc)
    (src / "libavcodec/h264pred.c").touch()
    subprocess.run([src / "configure", *FLAGS, "--cc=" + cc, "--enable-version3",
                    "--enable-libvive-h264-pred", f"--extra-cflags=-I{HERE}", f"--extra-ldflags=-L{link}"],
                   cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    args = p.parse_args()
    print(build(args.out.resolve(), args.archive.resolve(), args.native_c.resolve(), args.cc, args.j))
