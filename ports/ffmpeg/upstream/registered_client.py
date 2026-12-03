"""Compile a registered FFmpeg object and an independent client using the pinned build's recipes."""
from dataclasses import dataclass
from functools import cache
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

from .avclient import client_link

root = str(Path(__file__).resolve().parents[3])
if root not in sys.path:
    sys.path.insert(0, root)
from core.tools.observations import Difference, first_difference, report_failure, run_case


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


@dataclass(frozen=True)
class FixedClient:
    """A public C client with built-in requests and one result per stdout line."""
    feature: str
    source: Path

    def compare(self, stock, build):
        reference = subprocess.check_output([cached_client(stock, self.source)])
        result = subprocess.run([cached_client(build, self.source)], stdout=subprocess.PIPE)
        if result.returncode:
            return Difference(("status",), 0, result.returncode, "exit"), 0
        lines = reference.decode().splitlines(keepends=True)
        output = result.stdout.decode().splitlines(keepends=True)
        return first_difference(lines, output, ("lines",)), len(lines)

    def focused(self, stock_build, build, samples):
        diff, count = self.compare(stock_build, build)
        if diff:
            return report_failure(self.feature, {}, b"", diff)
        print(f"{self.source.name}: {count} observations match stock")
        return 0

    def replay(self, stock_build, build, case, *, reduce=None):
        if stock_build is None:
            raise ValueError(f"{self.feature} replay requires --stock DIR")

        def probe(options, data):
            return self.compare(stock_build, build)[0]

        return run_case(case, self.feature, probe, reduce=reduce)
