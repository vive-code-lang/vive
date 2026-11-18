"""Compile a registered FFmpeg object and an independent client using the pinned build's recipes."""
from functools import cache
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

from .avclient import client_link


@cache
def compile_recipe(build, rel):
    target = str(rel.with_suffix(".o"))
    dep = next(arg for arg in (build / rel.with_suffix(".d")).read_text().split()
               if arg.endswith("/" + str(rel)))
    lines = subprocess.check_output(["make", "-snW", dep, "V=1", target], cwd=build, text=True)
    return shlex.split(next(line for line in lines.splitlines() if f" -o {target} " in line))


def overlay(build, work, package):
    rel = Path(package.caller + ".c")
    dest = work / rel
    dest.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(build / "src" / rel, dest)
    patch = Path(__file__).resolve().parents[1] / package.patch
    subprocess.run(["git", "apply", "--include=" + str(rel), patch], cwd=work, check=True,
                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(work)})
    return dest


def registered_object(build, rel, source, output, *flags):
    source_dir = (build / "src" / rel.parent).resolve()
    cmd = [str(source) if x.endswith("/" + rel.name)
           else str(output.with_suffix(".d")) if x.endswith("/" + rel.with_suffix(".d").name)
           else x for x in compile_recipe(build, rel)]
    cmd[cmd.index("-o") + 1] = str(output)
    cmd[1:1] = ["-I" + str(source_dir), *flags]
    subprocess.run(cmd, cwd=build, check=True)
    return output


def _client_command(build, source, output, objects, archives):
    cmd = client_link_cached(build).copy()
    i = cmd.index("ffprobe_g")
    cmd[i:i + 1] = [output, "-std=c11", "-D_DARWIN_C_SOURCE", "-I", build, "-I",
                    (build / "src").resolve(), source, *objects]
    return [*cmd, *archives]


def link_client(build, source, output, objects=(), archives=()):
    subprocess.run(_client_command(build, source, output, objects, archives), cwd=build, check=True)
    return output


def cached_client(build, source, objects=(), archives=()):
    """Reuse the public probe while its actual C and linker inputs are current."""
    tools = str(Path(__file__).resolve().parents[3] / "core/tools")
    if tools not in sys.path:
        sys.path.insert(0, tools)
    from native_build_inputs import locked
    from native_objects import build_client

    build, source = build.resolve(), source.resolve()
    target = build / ".vive" / "clients" / source.relative_to(source.anchor).with_suffix("")

    def command(output):
        return _client_command(build, source, output, objects, archives)

    with locked(target):
        build_client(target, command, cwd=build)
    return target


client_link_cached = cache(client_link)


def compare_public_client(source):
    """Register a public C probe whose stdout records one observation per line."""
    def compare(stock, build, samples):
        root = str(Path(__file__).resolve().parents[3])
        if root not in sys.path:
            sys.path.insert(0, root)
        from ports.observations import first_difference

        def observe(directory):
            client = cached_client(directory, source)
            return subprocess.check_output([client]).decode().splitlines(keepends=True)

        expected = observe(stock)
        diff = first_difference(expected, observe(build))
        if diff:
            print(f"{source.name}: {diff}")
            return 1
        print(f"{source.name}: {len(expected)} observations match stock")
        return 0

    return compare
