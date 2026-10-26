"""Build pinned FFmpeg with the matched optional special PCM callbacks."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT / "upstream"))
from build import prepare
sys.path.insert(0, str(PORT))
from reference import CACHE

ENCODERS = ("s24daud", "vidc")
DECODERS = (*ENCODERS, "sga", "lxf", "f16le", "f24le")
ENTRIES = ("sga_decode_u8", *(f"{name}_{order}" for name in
           ("daud_encode", "daud_decode", "vidc_encode", "vidc_decode", "lxf_decode", "scale_float")
           for order in ("l", "b")))


def library(link, compiler, cc, runtime=CORE / "runtime", source=HERE / "samples.vive"):
    link.mkdir(parents=True, exist_ok=True)
    subprocess.run([compiler, "export-many", source, link,
                    *(v for n in ENTRIES for v in (n, "vive_" + n))], cwd=runtime.parent, check=True)
    objects = []
    for n in ENTRIES:
        obj = link / ("vive_" + n + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", obj.with_suffix(".c"), "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", link / "libvive_special_pcm.a", *objects], check=True)


def build(a, mode):
    base, core = a.out.resolve(), a.core.resolve()
    base.mkdir(parents=True, exist_ok=True)
    src, target = base / ("src-" + mode), base / mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(base))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
             "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe", "--enable-version3", "--cc=" + a.cc,
             "--enable-decoder=" + ",".join("pcm_" + n for n in DECODERS),
             "--enable-encoder=" + ",".join("pcm_" + n for n in ENCODERS)]
    if mode == "vive":
        link = base / "link"
        library(link, core / ".lake/build/bin/nativeC", a.cc, core / "runtime")
        patch = HERE / "special-pcm.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-libvive-special-pcm", "--extra-cflags=-I" + str(HERE) +
                  (" -DVIVE_SPECIAL_PCM_TESTS" if a.test_hooks else ""), "--extra-ldflags=-L" + str(link)]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=CACHE / "special-pcm")
    p.add_argument("--core", type=Path, default=CORE)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=6)
    args = p.parse_args()
    for mode in ("stock", "vive") if args.mode == "both" else (args.mode,):
        print(build(args, mode))
