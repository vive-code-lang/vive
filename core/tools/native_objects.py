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

if __package__:
    from . import native_build_inputs as deps
else:
    import native_build_inputs as deps


def _build(output, command, dependencies, lookup=deps.stamp, *, cwd=None, stdout=None,
           linking=False, run=None):
    output = Path(output).absolute()
    cwd = Path(cwd or ".").absolute()
    argv = list(map(str, command(output)))
    executable = shutil.which(argv[0]) or argv[0]
    environment = deps.compiler_environment()
    if linking:
        environment.update(deps.linker_environment())
    recipe = [str(cwd), executable, argv, environment]
    receipt = output.parent / ".vive" / (output.name + ".build.json")
    started = time.time_ns()
    options, responses = deps.driver_inputs(argv, cwd)
    if responses:
        recipe.append(list(map(str, responses)))
    if responses is not None and deps.current(receipt, recipe, lookup=lookup):
        return False

    output.parent.mkdir(parents=True, exist_ok=True)
    execute = run or subprocess.run
    with tempfile.TemporaryDirectory(dir=output.parent) as staging:
        fresh = Path(staging) / output.name
        with stdout(fresh) if stdout else nullcontext() as stream:
            execute(command(fresh), cwd=cwd, env={**os.environ, "TMPDIR": staging},
                    stdout=stream, check=True)
        inputs = None
        if responses is not None and (selected := dependencies(fresh)) is not None:
            paths = [cwd / executable, *(cwd / p for p in selected), *responses]
            # With multiple sources the compiler can overwrite the first depfile.
            if not linking or {cwd / s for s in deps.driver_sources(options)}.issubset(paths):
                inputs = deps.capture_inputs(paths, started)
        deps.replace_if_changed(output, fresh)
    deps.remember(receipt, recipe, inputs, [output])
    return True


def compile_object(source, output, cc, flags=(), *, lookup=deps.stamp):
    """Report whether cc ran. A batch over fixed inputs can share a cached stamp lookup."""
    flags = tuple(flags)

    def command(obj):
        return [cc, *flags, "-MD", "-MF", f"{obj}.d", "-MT", "object", "-c", source, "-o", obj]

    return _build(output, command, lambda obj: deps.read_dependencies(Path(f"{obj}.d")), lookup)


def build_rust_tool(source, output, rustc):
    """Compile a build-time executable for the host and track its Rust sources."""
    def command(binary):
        return [rustc, "--edition=2021", source, f"--emit=dep-info={binary}.d,link", "-o", binary]

    return _build(output, command, lambda binary: deps.read_dependencies(Path(f"{binary}.d")))


def build_client(output, command, *, cwd, run=None, strict_trace=True):
    """Track compiler headers and the linker's actual selected inputs."""
    cwd = Path(cwd).absolute()
    linker = deps.LinkerInputs(darwin=sys.platform == "darwin")

    def compile_and_link(binary):
        return [*command(binary), "-MD", "-MF", f"{binary}.d", "-MT", "client", *linker.flags(binary)]

    def dependencies(binary):
        try:
            linked = linker.files(binary, cwd)
        except ValueError:
            if strict_trace:
                raise
            # Linker diagnostics can share stdout with the list of inputs.
            return None
        return [*deps.read_dependencies(Path(f"{binary}.d")), *linked]

    return _build(output, compile_and_link, dependencies, cwd=cwd, linking=True, stdout=linker.stdout, run=run)


def assemble_archive(output, objects):
    """Package exactly the ordered members and report whether the archiver ran."""
    objects = tuple(objects)
    ar = shlex.split(os.environ.get("AR", "ar"))
    return _build(output, lambda archive: [*ar, "rcs", archive, *objects], lambda _: objects)


def link_executable(output, objects, cc):
    """Link a consumer of generated objects and archives."""
    objects = tuple(objects)
    return _build(output, lambda binary: [cc, *objects, '-o', binary], lambda _: objects, linking=True)
