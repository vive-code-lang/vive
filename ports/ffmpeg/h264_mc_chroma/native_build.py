"""Build the H.264-only chroma motion compensation substitution at FFmpeg n8.1.1."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UP = HERE.parent / "upstream"
sys.path.insert(0, str(UP))
from build import CACHE, REPO, prepare
from h264_idct_build import FLAGS

NAMES = ("h264_mc_chroma", "h264_mc_chroma_shared")
OUT = CACHE / "h264-mc-chroma"


def library(link, native, cc, runtime=None):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for name in NAMES:
        c = link / (name + ".c")
        with c.open("w") as output:
            subprocess.run([native, "export", HERE / "chroma.vive", name, "vive_" + name],
                           stdout=output, check=True)
        obj = c.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime or REPO / "core/runtime",
                        "-c", c, "-o", obj], check=True)
        objects.append(obj)
    lib = link / "libvive_h264_mc_chroma.a"
    subprocess.run(["ar", "rcs", lib, *objects], check=True)
    return lib


def build(out, archive, native, runtime, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out / "src-vive", out / "vive", out / "link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    patch = HERE / "register.patch"
    if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                      capture_output=True).returncode:
        subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
    library(link, native, cc, runtime)
    (src / "libavcodec/h264_slice.c").touch()
    subprocess.run([src / "configure", *FLAGS, "--cc=" + cc, "--enable-version3",
                    "--enable-libvive-h264-mc-chroma", f"--extra-cflags=-I{HERE}", f"--extra-ldflags=-L{link}"],
                   cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=REPO / "core/runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    a = p.parse_args()
    print(build(a.out.resolve(), a.archive.resolve(), a.native_c.resolve(), a.runtime.resolve(),
                a.cc, a.j))
