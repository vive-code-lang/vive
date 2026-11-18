"""Incremental C object and archive builds within a locked consumer build."""
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from native_build_inputs import current, remember, stamp


def read_dependencies(path):
    """Read the inputs of the first compiler depfile rule, relative to the build cwd."""
    rule = path.read_text().replace("\\\n", " ").split("\n", 1)[0]
    words = re.findall(r"(?:\\.|[^\s\\])+", rule.split(":", 1)[1])
    return [Path(re.sub(r"\\([\s#])", r"\1", word).replace("$$", "$")) for word in words]


def _build(output, command, dependencies, lookup=stamp, *, cwd=None):
    output = Path(output).absolute()
    cwd = Path(cwd or ".").absolute()
    argv = list(map(str, command(output)))
    executable = shutil.which(argv[0]) or argv[0]
    environment = ("CPATH", "C_INCLUDE_PATH", "SDKROOT", "DEVELOPER_DIR",
                   "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE")
    recipe = [str(cwd), executable, argv, {key: os.environ.get(key) for key in environment}]
    receipt = output.parent / ".vive" / (output.name + ".build.json")
    if current(receipt, recipe, lookup=lookup):
        return False

    output.parent.mkdir(parents=True, exist_ok=True)
    started = time.time_ns()
    with tempfile.TemporaryDirectory(dir=output.parent) as staging:
        fresh = Path(staging) / output.name
        subprocess.run(command(fresh), cwd=cwd, env={**os.environ, "TMPDIR": staging}, check=True)
        inputs = [cwd / executable, *(cwd / p for p in dependencies(fresh)
                                      if not (cwd / p).is_relative_to(fresh.parent))]
        if not output.exists() or fresh.read_bytes() != output.read_bytes():
            fresh.replace(output)
    remember(receipt, recipe, inputs, [output], started)
    return True


def compile_object(source, output, cc, flags=(), *, lookup=stamp):
    """Report whether cc ran. A batch over fixed inputs can share a cached stamp lookup."""
    flags = tuple(flags)

    def command(obj):
        return [cc, *flags, "-MD", "-MF", f"{obj}.d", "-MT", "object", "-c", source, "-o", obj]

    return _build(output, command, lambda obj: read_dependencies(Path(f"{obj}.d")), lookup)


def _link_dependencies(depfile):
    if sys.platform == "darwin":
        # ld64 dependency_info encodes each input as 0x10, path, NUL.
        return [Path(os.fsdecode(record[1:])) for record in depfile.read_bytes().split(b"\0")
                if record and record[0] == 0x10]
    return read_dependencies(depfile)


def build_client(output, command, *, cwd):
    """Build a single C source with a project's link recipe and track both depfiles.

    The linker records the actual archives and libraries selected by -L and -l.
    Clang's temporary object lives in the staging directory.
    """
    linker = "-dependency_info" if sys.platform == "darwin" else "--dependency-file"

    def compile_and_link(binary):
        return [*command(binary), "-MD", "-MF", f"{binary}.d", "-MT", "client",
                "-Xlinker", linker, "-Xlinker", f"{binary}.ld"]

    def dependencies(binary):
        return [*read_dependencies(Path(f"{binary}.d")), *_link_dependencies(Path(f"{binary}.ld"))]

    return _build(output, compile_and_link, dependencies, cwd=cwd)


def assemble_archive(output, objects):
    """Package exactly the ordered members and report whether the archiver ran."""
    objects = tuple(objects)
    ar = shlex.split(os.environ.get("AR", "ar"))
    return _build(output, lambda archive: [*ar, "rcs", archive, *objects], lambda _: objects)


def link_executable(output, objects, cc):
    """Link a consumer of generated objects and archives."""
    objects = tuple(objects)
    return _build(output, lambda binary: [cc, *objects, '-o', binary], lambda _: objects)
