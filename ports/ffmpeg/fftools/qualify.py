"""Relink the real ffmpeg command with selected checked fftools components."""
import argparse
from importlib import import_module
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

PORT = Path(__file__).resolve().parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))

from fftools.build import library as option_library

def compile_command(stock, changed, target):
    answer = subprocess.check_output(["make", "-snW", changed, "V=1", target], cwd=stock, text=True)
    candidates = [shlex.split(line) for line in answer.splitlines() if f" -o {target} " in line]
    command, = candidates
    return command


def build(stock, out, packages, compiler):
    original = (stock / "src").resolve()
    source = out / "source"
    link = out / "link"
    source.mkdir(parents=True, exist_ok=True)
    patches = [PORT / p.patch for p in packages]
    paths = {line.removeprefix("--- a/") for patch in patches for line in patch.read_text().splitlines()
             if line.startswith("--- a/")}
    for name in paths:
        destination = source / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original / name, destination)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    for patch in patches:
        subprocess.run(["git", "apply", patch], cwd=source, env=env, check=True)
    cmdutils = "fftools/cmdutils.c"
    shutil.copyfile(original / cmdutils, source / cmdutils)
    subprocess.run(["git", "apply", "--include=" + cmdutils, PORT / "fftools/ffmpeg.patch"],
                   cwd=source, env=env, check=True)
    (source / "config.h").write_text((stock / "config.h").read_text() + "\n#define CONFIG_LIBVIVE_FFTOOLS 1\n")

    link_args = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
    libraries = [pkg.library(link, compiler, link_args[0], CORE / "runtime") for pkg in packages]
    libraries.append(option_library(link, compiler, link_args[0], CORE / "runtime"))
    # Archives follow all command objects and precede their libav dependencies.
    end = max(i for i, arg in enumerate(link_args) if arg.startswith("fftools/") and arg.endswith(".o")) + 1
    link_args[end:end] = [str(archive) for archive in libraries]
    units = dict.fromkeys(["fftools/cmdutils", *(unit for pkg in packages for unit in
                          (pkg.caller, *(name for name, _ in pkg.additional_callers)))])
    for unit in units:
        unit_source = unit + ".c"
        target = unit + ".o"
        obj = out / target
        obj.parent.mkdir(parents=True, exist_ok=True)
        command = compile_command(stock, "src/" + unit_source, target)
        command[1:1] = ["-I" + str(link), "-I" + str(link / "include"), "-I" + str(source),
                        "-I" + str((original / unit_source).parent)]
        command[command.index("-MF") + 1] = str(obj.with_suffix(".d"))
        command[command.index("-MT") + 1] = str(obj)
        command[command.index("-o") + 1] = str(obj)
        command[command.index("src/" + unit_source)] = str(source / unit_source)
        subprocess.run(command, cwd=stock, check=True)
        link_args[link_args.index(target)] = str(obj)
    executable = out / "ffmpeg"
    link_args[link_args.index("-o") + 1] = str(executable)
    subprocess.run(link_args, cwd=stock, check=True)
    return executable


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("packages", nargs="+", help="module names under upstream/packages")
    args = p.parse_args()
    packages = [import_module("upstream.packages." + name).package for name in args.packages]
    print(build(args.stock_build.resolve(), args.out.resolve(), packages, args.native_c.resolve()))
