"""Build the checked packet filters used by upstream FFmpeg."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
POLICIES = ("bsf_chomp", "bsf_prefix", "bsf_prepend")
FILTERS = ("bsf_filter_chomp", "bsf_filter_dump")
ENTRIES = POLICIES + FILTERS


def library(directory, native, cc, runtime=None):
    runtime = runtime or Path(native).resolve().parents[3] / "runtime"
    objects = []
    for name in ENTRIES:
        owner = HERE / ("custody.vive" if name in FILTERS else "packet.vive")
        trust = ["--trust-foreign-module", owner] if name in FILTERS else []
        source = directory / (name + ".c")
        with source.open("w") as output:
            subprocess.run([native, "export", owner, name, "vive_" + name, *trust],
                           stdout=output, check=True)
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime,
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", directory / "libvive_bsf.a", *objects], check=True)


def registered(a):
    sys.path.insert(0, str(HERE.parent))
    from upstream.build import prepare
    base, core = a.out.resolve(), a.core.resolve()
    base.mkdir(parents=True, exist_ok=True)
    src, target = base / ("src-" + a.mode), base / a.mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(base))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
             "--enable-version3", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
             "--enable-demuxer=data,mov", "--enable-muxer=data", "--enable-decoder=mpeg4",
             "--enable-bsf=chomp,dump_extradata", "--cc=" + a.cc]
    if a.mode == "vive":
        link = base / "link"
        link.mkdir(exist_ok=True)
        library(link, core / ".lake/build/bin/nativeC", a.cc, core / "runtime")
        patch = HERE / "ffmpeg.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-libvive-bsf", "--extra-ldflags=-L" + str(link),
                  "--extra-cflags=-I" + str(HERE) + (" -DVIVE_BSF_CUSTODY_TESTS" if a.test_hooks else "")]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)


if __name__ == "__main__":
    repo = HERE.parents[2]
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--mode", choices=("stock", "vive"), required=True)
    p.add_argument("--core", type=Path, default=repo / "core")
    p.add_argument("--archive", type=Path, default=repo / ".research-cache/ffmpeg/n8.1.1.tar.gz")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=6)
    registered(p.parse_args())
