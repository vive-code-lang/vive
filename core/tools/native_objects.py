"""Incremental C object and archive builds within a locked consumer build."""
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile
import time

from native_build_inputs import current, remember, stamp


def read_dependencies(path):
    """Read the inputs of the first compiler depfile rule, relative to the build cwd."""
    rule = path.read_text().replace("\\\n", " ").split("\n", 1)[0]
    words = re.findall(r"(?:\\.|[^\s\\])+", rule.split(":", 1)[1])
    return [Path(re.sub(r"\\([\s#])", r"\1", word).replace("$$", "$")) for word in words]


def _build(output, command, dependencies, lookup=stamp):
    output = Path(output)
    argv = list(map(str, command(output)))
    executable = shutil.which(argv[0]) or argv[0]
    environment = ("CPATH", "C_INCLUDE_PATH", "SDKROOT", "DEVELOPER_DIR",
                   "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE")
    recipe = [os.getcwd(), executable, argv, {key: os.environ.get(key) for key in environment}]
    receipt = output.parent / ".vive" / (output.name + ".build.json")
    if current(receipt, recipe, lookup=lookup):
        return False

    output.parent.mkdir(parents=True, exist_ok=True)
    started = time.time_ns()
    with tempfile.TemporaryDirectory(dir=output.parent) as staging:
        fresh = Path(staging) / output.name
        subprocess.run(command(fresh), check=True)
        inputs = [Path(executable), *dependencies(fresh)]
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


def assemble_archive(output, objects):
    """Package exactly the ordered members and report whether the archiver ran."""
    objects = tuple(objects)
    ar = shlex.split(os.environ.get("AR", "ar"))
    return _build(output, lambda archive: [*ar, "rcs", archive, *objects], lambda _: objects)
