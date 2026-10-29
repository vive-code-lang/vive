"""Build original SDL2 FFplay with its checked clocks and frame scheduler."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CLOCK = HERE.parent / "clock"
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from play.clock.build import FLAGS, library as clock_library
from upstream.build import prepare

PROCS = ("play_refresh_schedule", "play_refresh_drop")


def export_library(link, native, runtime, cc, source, procs, header, filename, flags=()):
    link.mkdir(parents=True, exist_ok=True)
    objects = []
    for name in procs:
        c = link / (name + ".c")
        obj = c.with_suffix(".o")
        with c.open("w") as dst:
            subprocess.run([native, "export", source, name,
                            "vive_" + name], stdout=dst, check=True)
        subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-fno-fast-math", "-frounding-math",
                        "-ffp-contract=off", *flags, "-I", runtime, "-include",
                        header, "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = link / filename
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def library(link, native, runtime, cc, source=None, flags=()):
    return export_library(link, native, runtime, cc, source or HERE / "refresh.vive", PROCS,
                          HERE / "vive_ffplay_refresh.h", "libvive_ffplay_refresh.a", flags)


def register_components(src, patches, env):
    # Later components can change the context of an earlier patch. Undo in
    # reverse order on a private copy before installing the requested stack.
    paths = {line[6:] for patch in patches for line in patch.read_text().splitlines()
             if line.startswith("--- a/")}
    with tempfile.TemporaryDirectory(dir=src.parent) as tmp:
        staged = Path(tmp)
        for name in paths:
            (staged / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src / name, staged / name)
        restored = 0
        for patch in reversed(patches):
            undo = ["git", "apply", "--reverse"]
            if not subprocess.run([*undo, "--check", patch], cwd=staged, env=env,
                                  capture_output=True).returncode:
                subprocess.run([*undo, patch], cwd=staged, env=env, check=True)
                restored += 1
        if restored == len(patches):
            return
        for patch in patches:
            subprocess.run(["git", "apply", patch], cwd=staged, env=env, check=True)
        for name in paths:
            shutil.copyfile(staged / name, src / name)


def build(args, extra_components=(), extra_flags=()):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, product = out / ("src-" + args.mode), out / args.mode
    if args.source is None:
        prepare(src, args.archive)
    elif not src.exists():
        shutil.copytree(args.source, src, symlinks=True)
    product.mkdir(exist_ok=True)
    flags = [*FLAGS, "--cc=" + args.cc, *extra_flags]
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    if args.mode == "vive":
        link, core = out / "link", args.core.resolve()
        components = [("clock", CLOCK, clock_library), ("refresh", HERE, library), *extra_components]
        for _, directory, make_library in components:
            make_library(link, core / ".lake/build/bin/nativeC", core / "runtime", args.cc)
        register_components(src, [directory / "ffmpeg.patch" for _, directory, _ in components], env)
        flags += ["--enable-version3", *("--enable-libvive-ffplay-" + n for n, _, _ in components),
                  "--extra-cflags=" + " ".join("-I" + str(d) for _, d, _ in components),
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=product, env=env, check=True)
    subprocess.run(["make", f"-j{args.jobs}", "ffplay", "ffmpeg"], cwd=product, env=env, check=True)


def arguments(description):
    p = argparse.ArgumentParser(description=description)
    p.add_argument("mode", choices=("stock", "vive"))
    inputs = p.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--archive", type=Path)
    inputs.add_argument("--source", type=Path, help="Pristine extracted FFmpeg 8.1.1 source")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    p.add_argument("--cc", default="cc")
    p.add_argument("-j", dest="jobs", type=int, default=1)
    return p.parse_args()


if __name__ == "__main__":
    build(arguments(__doc__))
