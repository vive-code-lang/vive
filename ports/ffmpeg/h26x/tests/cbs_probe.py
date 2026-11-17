"""Compile a VVC syntax probe with its registered FFmpeg object's flags and libraries."""
from functools import cache
import os
from pathlib import Path
import re
import shlex
from shutil import copyfile
import subprocess

from qoi_upstream_check import link_line

UNIT = Path("libavcodec/cbs_h266.c")


@cache
def compiler_command(build):
    target = str(UNIT.with_suffix(".o"))
    deps = (build / UNIT.with_suffix(".d")).read_text()
    candidates = [*re.findall(r"(?:^|\s)([^\s\\]*libavcodec/cbs_h266\.c)(?=\s|$)", deps),
                  str(Path("src") / UNIT), str((build / "src" / UNIT).resolve())]
    for source in dict.fromkeys(candidates):
        lines = subprocess.check_output(["make", "-snW", source, "V=1", target], cwd=build, text=True)
        commands = [shlex.split(line) for line in lines.splitlines() if f" -o {target} " in line]
        if commands:
            command, = commands
            return command
    raise ValueError(f"cannot locate the compile recipe for {target} in {build}")


@cache
def link_command(build):
    return [arg for arg in link_line(build) if not arg.endswith(".o")]


def compile_probe(build, work, source, cc, label, *, native_patches=(), defines=()):
    command = compiler_command(build).copy()
    obj, exe = work / (label + ".o"), work / label
    command[0] = cc
    command[command.index("-o") + 1] = str(obj)
    if "-MF" in command:
        command[command.index("-MF") + 1] = str(work / (label + ".d"))
    if "-MT" in command:
        command[command.index("-MT") + 1] = str(obj)
    command[next(i for i, arg in enumerate(command) if arg.endswith(str(UNIT)))] = str(source)
    options = list(defines)
    if native_patches:
        overlay = work / (label + "-source")
        (overlay / "libavcodec").mkdir(parents=True)
        for name in ("cbs_h266.c", "cbs_h266.h", "cbs_h266_syntax_template.c"):
            copyfile(build / "src/libavcodec" / name, overlay / "libavcodec" / name)
        for patch in native_patches:
            subprocess.run(["git", "apply", patch], cwd=overlay,
                           env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)}, check=True)
        options.extend(("-I", str(overlay), "-I", str(build / "src/libavcodec")))
    command[1:1] = options
    subprocess.run(command, cwd=build, check=True)
    link = link_command(build).copy()
    link[1:1] = [obj]
    link[link.index("-o") + 1] = exe
    subprocess.run(link, cwd=build, check=True)
    return exe
