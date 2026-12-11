"""Incremental native build steps within a locked consumer build."""
from contextlib import nullcontext
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

from native_build_inputs import (
    LinkerInputs, compiler_environment, current, driver_inputs, linker_environment, read_dependencies, remember, stamp,
)


def _build(output, command, dependencies, lookup=stamp, *, cwd=None, stdout=None, linking=False):
    output = Path(output).absolute()
    cwd = Path(cwd or ".").absolute()
    argv = list(map(str, command(output)))
    executable = shutil.which(argv[0]) or argv[0]
    environment = compiler_environment()
    if linking:
        environment.update(linker_environment())
    recipe = [str(cwd), executable, argv, environment]
    receipt = output.parent / ".vive" / (output.name + ".build.json")
    started = time.time_ns()
    _, responses = driver_inputs(argv, cwd)
    if responses:
        recipe.append(list(map(str, responses)))
    if responses is not None and current(receipt, recipe, lookup=lookup):
        return False

    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as staging:
        fresh = Path(staging) / output.name
        with stdout(fresh) if stdout else nullcontext() as stream:
            subprocess.run(command(fresh), cwd=cwd, env={**os.environ, "TMPDIR": staging},
                           stdout=stream, check=True)
        inputs = [cwd / executable, *(cwd / p for p in dependencies(fresh))]
        if not output.exists() or fresh.read_bytes() != output.read_bytes():
            fresh.replace(output)
    if responses is None:
        receipt.unlink(missing_ok=True)
    else:
        remember(receipt, recipe, inputs + responses, [output], started)
    return True


def compile_object(source, output, cc, flags=(), *, lookup=stamp):
    """Report whether cc ran. A batch over fixed inputs can share a cached stamp lookup."""
    flags = tuple(flags)

    def command(obj):
        return [cc, *flags, "-MD", "-MF", f"{obj}.d", "-MT", "object", "-c", source, "-o", obj]

    return _build(output, command, lambda obj: read_dependencies(Path(f"{obj}.d")), lookup)


def build_rust_tool(source, output, rustc):
    """Compile a build-time executable for the host and track its Rust sources."""
    def command(binary):
        return [rustc, "--edition=2021", source, f"--emit=dep-info={binary}.d,link", "-o", binary]

    return _build(output, command, lambda binary: read_dependencies(Path(f"{binary}.d")))


def build_client(output, command, *, cwd):
    """Track compiler headers and the linker's actual selected inputs."""
    cwd = Path(cwd).absolute()
    linker = LinkerInputs(darwin=sys.platform == "darwin")

    def compile_and_link(binary):
        return [*command(binary), "-MD", "-MF", f"{binary}.d", "-MT", "client", *linker.flags(binary)]

    def dependencies(binary):
        return [*read_dependencies(Path(f"{binary}.d")), *linker.files(binary, cwd)]

    return _build(output, compile_and_link, dependencies, cwd=cwd, linking=True, stdout=linker.stdout)


def assemble_archive(output, objects):
    """Package exactly the ordered members and report whether the archiver ran."""
    objects = tuple(objects)
    ar = shlex.split(os.environ.get("AR", "ar"))
    return _build(output, lambda archive: [*ar, "rcs", archive, *objects], lambda _: objects)


def link_executable(output, objects, cc):
    """Link a consumer of generated objects and archives."""
    objects = tuple(objects)
    return _build(output, lambda binary: [cc, *objects, '-o', binary], lambda _: objects, linking=True)
