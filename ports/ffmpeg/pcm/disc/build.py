"""Build the pinned FFmpeg disc PCM libraries and public AVCodec fixture."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from build import CACHE, prepare

CORE = HERE.parents[3] / "core"
EXPORTS = ("dvd_decode", "dvd_encode", "bluray_decode", "bluray_encode")


def library(link, core, cc, native=None):
    native = Path(native) if native is not None else core / ".lake/build/bin/nativeC"
    link.mkdir(exist_ok=True)
    objs = []
    for name in EXPORTS:
        source = link / (name + ".c")
        with source.open("w") as out:
            subprocess.run([native, "export", HERE / "disc.vive", name, "vive_" + name],
                           cwd=core, check=True, stdout=out)
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", source, "-o", obj], check=True)
        objs.append(obj)
    archive = link / "libvive_disc_pcm.a"
    subprocess.run(["ar", "rcs", archive, *objs], check=True)
    return archive


def build(args, mode):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, args.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    codecs = "pcm_dvd,pcm_bluray"
    flags = ["--disable-everything", "--disable-programs", "--disable-autodetect", "--disable-doc",
             "--disable-debug", "--disable-network", "--enable-decoder=" + codecs, "--enable-encoder=" + codecs,
             "--cc=" + args.cc]
    if mode == "vive":
        link = out / "link"
        library(link, args.core.resolve(), args.cc)
        patch = HERE / "disc-pcm.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-version3", "--enable-libvive-disc-pcm", "--extra-cflags=-I" + str(HERE),
                  "--extra-ldflags=-L" + str(link)]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "libavcodec/libavcodec.a", "libavutil/libavutil.a"],
                   cwd=target, env=env, check=True)
    return target


def client(build, cc, reject=False):
    flags = {}
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        if "=" in line:
            key, val = line.split("=", 1)
            flags[key] = val
    exe = build / ("disc-api-reject" if reject else "disc-api")
    subprocess.run([cc, "-std=c11", "-I", build, "-I", (build / "src").resolve(), HERE / "api.c", *([HERE / "reject.c"] if reject else []), "-o", exe,
                    build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *(["-L" + str(build.parent / "link")] if build.name == "vive" else []),
                    *shlex.split(flags["EXTRALIBS-avcodec"]),
                    *shlex.split(flags["EXTRALIBS-avutil"])], cwd=build, check=True)
    return exe


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=CACHE / "disc-pcm")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--core", type=Path, default=CORE)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", "--jobs", type=int, default=4)
    a = p.parse_args()
    for m in ("stock", "vive") if a.mode == "both" else (a.mode,):
        target = build(a, m)
        print(client(target, a.cc))
        if m == "vive":
            print(client(target, a.cc, reject=True))
