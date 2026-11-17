"""Build the checked H.264 quarter-pixel tables in the pinned FFmpeg decoder."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "upstream"))
from build import CACHE, prepare
from h264_idct_build import FLAGS

NAMES = ("h264_qpel_filter", "h264_qpel_write")
EXPORTS = (*NAMES, "h264_qpel_predict")


def library(link, native, cc, runtime=None, source=None):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for name in EXPORTS:
        c = link / (name + ".c")
        with c.open("w") as output:
            subprocess.run([native, "export", source or HERE / "qpel.vive", name, "vive_" + name],
                           check=True, stdout=output)
        obj = c.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime or ROOT / "core/runtime",
                        "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_h264_mc_luma.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(out, archive, native, cc, jobs, runtime=None):
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out / "src-vive", out / "vive", out / "link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    patch = HERE / "register.patch"
    if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                      env=env, capture_output=True).returncode:
        subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
    library(link, native, cc, runtime=runtime)
    shared = ("--enable-decoder=rv30,rv40,snow,rawvideo", "--enable-encoder=snow", "--enable-parser=rv34",
              "--enable-demuxer=rm,nut,rawvideo", "--enable-muxer=framecrc,framemd5,nut")
    subprocess.run([src / "configure", *FLAGS, *shared, "--cc=" + cc, "--enable-version3",
                    "--enable-libvive-h264-mc-luma", f"--extra-cflags=-I{HERE}",
                    f"--extra-ldflags=-L{link}"], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=CACHE / "h264-mc-luma")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--core", type=Path, default=ROOT / "core",
                   help="Vive Core directory supplying the compiler and runtime headers")
    p.add_argument("--native-c", type=Path, help="override nativeC from --core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    a = p.parse_args()
    core = a.core.resolve()
    native = (a.native_c or core / ".lake/build/bin/nativeC").resolve()
    print(build(a.out.resolve(), a.archive.resolve(), native, a.cc, a.j, core / "runtime"))
