"""Incremental C object and archive builds within a locked consumer build."""
from contextlib import nullcontext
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


def response_inputs(argv, cwd):
    """GNU-style driver and linker response files, including nested @files."""
    files = set()
    pending = list(argv)
    while pending:
        arg = pending.pop()
        if arg.startswith("-Wl,"):
            pending.extend(arg[4:].split(","))
        elif arg.startswith("@"):
            path = cwd / arg[1:]
            if path in files:
                continue
            files.add(path)
            try:
                pending.extend(shlex.split(path.read_text()))
            except (OSError, UnicodeError, ValueError):
                # Let the driver interpret spellings we cannot track.
                return None
    return sorted(files)


def _build(output, command, dependencies, lookup=stamp, *, cwd=None, stdout=None):
    output = Path(output).absolute()
    cwd = Path(cwd or ".").absolute()
    argv = list(map(str, command(output)))
    executable = shutil.which(argv[0]) or argv[0]
    environment = ("CPATH", "C_INCLUDE_PATH", "SDKROOT", "DEVELOPER_DIR",
                   "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE")
    recipe = [str(cwd), executable, argv, {key: os.environ.get(key) for key in environment}]
    receipt = output.parent / ".vive" / (output.name + ".build.json")
    started = time.time_ns()
    responses = response_inputs(argv, cwd)
    if responses:
        recipe.append(list(map(str, responses)))
    if responses is not None and current(receipt, recipe, lookup=lookup):
        return False

    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as staging:
        fresh = Path(staging) / output.name
        with stdout(fresh).open("wb") if stdout else nullcontext() as stream:
            subprocess.run(command(fresh), cwd=cwd, env={**os.environ, "TMPDIR": staging},
                           stdout=stream, check=True)
        inputs = [cwd / executable, *(cwd / p for p in dependencies(fresh)
                                      if not (cwd / p).resolve().is_relative_to(fresh.parent.resolve()))]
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


def _link_dependencies(depfile):
    if sys.platform == "darwin":
        # ld64 dependency_info encodes each input as 0x10, path, NUL.
        return [Path(os.fsdecode(record[1:])) for record in depfile.read_bytes().split(b"\0")
                if record and record[0] == 0x10]
    # GNU ld emits one literal path per continuation, indented two spaces.
    # Splitting this format on whitespace turns one archive into missing files.
    rule = depfile.read_text().split("\n\n", 1)[0].rstrip("\n")
    paths = rule.split(" \\\n  ")
    if len(paths) > 1 and paths[0].endswith(":"):
        return [Path(name) for name in paths[1:]]
    return read_dependencies(depfile)


def _trace_dependencies(path, *, cwd, temporary):
    """Read GNU/LLD trace paths; an unknown format must not create a cache hit.

    Spaces belong to a filename. GNU's second --trace includes archive members
    as (archive)member; LLD prints archive(member). Thin members are real inputs,
    unlike embedded members of an ordinary archive. Only known staging files
    may disappear before the driver returns.
    """
    inputs = []
    lines = os.fsdecode(path.read_bytes()).splitlines()
    if not any(lines):
        raise ValueError("linker produced no input trace; cannot cache the client")
    for name in lines:
        if not name:
            continue
        direct = cwd / name
        pairs = []
        if name.startswith("("):
            pairs.extend((name[1:i], name[i+1:]) for i, c in enumerate(name)
                         if c == ")" and name[i+1:])
        if name.endswith(")"):
            pairs.extend((name[:i], name[i+1:-1]) for i, c in enumerate(name)
                         if c == "(" and i and name[i+1:-1])
        archives = []
        for archive, member in pairs:
            archive = cwd / archive
            if archive.is_file():
                with archive.open("rb") as stream:
                    kind = stream.read(8)
                if kind in (b"!<arch>\n", b"!<thin>\n"):
                    archives.append((archive, member, kind))
        if direct.is_file():
            if archives:
                raise ValueError(f"ambiguous linker input trace: {name!r}")
            if not direct.resolve().is_relative_to(temporary.resolve()):
                inputs.append(direct)
            continue
        if not pairs and direct.resolve().is_relative_to(temporary.resolve()):
            continue
        if len(archives) != 1:
            raise ValueError(f"unsupported linker input trace: {name!r}")
        archive, member, kind = archives[0]
        inputs.append(archive)
        if kind == b"!<thin>\n":
            member = archive.parent / member
            if not member.resolve().is_relative_to(temporary.resolve()):
                if not member.is_file():
                    raise ValueError(f"missing thin archive input in linker trace: {name!r}")
                inputs.append(member)
    return list(dict.fromkeys(inputs))


def build_client(output, command, *, cwd):
    """Track compiler headers and the linker's actual selected inputs.

    GNU ld dependency files can omit archives/startup objects. On ELF, capture
    --trace as well; passing it twice includes GNU archive members. These flags
    also invalidate recipes recorded before complete input tracking. ld64 keeps
    its existing dependency_info path. Unsupported trace output fails closed.
    """
    cwd = Path(cwd).absolute()
    darwin = sys.platform == "darwin"
    linker = "-dependency_info" if darwin else "--dependency-file"

    def compile_and_link(binary):
        trace = [] if darwin else ["-Xlinker", "--trace", "-Xlinker", "--trace"]
        return [*command(binary), "-MD", "-MF", f"{binary}.d", "-MT", "client",
                "-Xlinker", linker, "-Xlinker", f"{binary}.ld", *trace]

    def dependencies(binary):
        inputs = [*read_dependencies(Path(f"{binary}.d")),
                  *_link_dependencies(Path(f"{binary}.ld"))]
        if not darwin:
            inputs += _trace_dependencies(Path(f"{binary}.trace"), cwd=cwd,
                                          temporary=binary.parent)
        return inputs

    return _build(output, compile_and_link, dependencies, cwd=cwd,
                  stdout=None if darwin else lambda binary: Path(f"{binary}.trace"))


def assemble_archive(output, objects):
    """Package exactly the ordered members and report whether the archiver ran."""
    objects = tuple(objects)
    ar = shlex.split(os.environ.get("AR", "ar"))
    return _build(output, lambda archive: [*ar, "rcs", archive, *objects], lambda _: objects)


def link_executable(output, objects, cc):
    """Link a consumer of generated objects and archives."""
    objects = tuple(objects)
    return _build(output, lambda binary: [cc, *objects, '-o', binary], lambda _: objects)
