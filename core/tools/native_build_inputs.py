"""File dependencies for native build steps in a persistent output directory."""
from contextlib import contextmanager, nullcontext
import fcntl
import json
import os
from pathlib import Path
import re
import tempfile


def compiler_environment():
    keys = ("CPATH", "C_INCLUDE_PATH", "SDKROOT", "DEVELOPER_DIR",
            "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE")
    return {key: os.environ.get(key) for key in keys}


def linker_environment():
    return {key: os.environ[key] for key in ("LIBRARY_PATH", "LD_RUN_PATH") if key in os.environ}


def driver_inputs(argv, cwd):
    """Collect argument spellings and response files, including nested @files."""
    files, options = set(), set()
    pending = list(argv)
    while pending:
        arg = pending.pop()
        if arg.startswith("-Wl,"):
            pending.extend(arg[4:].split(","))
        elif arg.startswith("@"):
            import shlex
            path = cwd / arg[1:]
            if path in files:
                continue
            try:
                pending.extend(shlex.split(path.read_text()))
            except FileNotFoundError:
                # Mach-O loader paths can look like response files.
                if arg.partition("/")[0] in ("@rpath", "@loader_path", "@executable_path"):
                    continue
                return set(argv), None
            except (OSError, UnicodeError, ValueError):
                # Let the driver interpret spellings we cannot track.
                return set(argv), None
            files.add(path)
        else:
            options.add(arg)
    return options, sorted(files)


def driver_sources(options):
    """Sources a driver can compile during a link, including headers passed with -x c."""
    suffixes = (".c", ".C", ".cc", ".cpp", ".cxx", ".m", ".mm", ".S", ".h")
    return {str(Path(arg)) for arg in options if not arg.startswith("-") and arg.endswith(suffixes)}


def read_dependencies(path):
    """Read the inputs of the first compiler depfile rule, relative to the build cwd."""
    rule = path.read_text().replace("\\\n", " ").split("\n", 1)[0]
    words = re.findall(r"(?:\\.|[^\s\\])+", rule.split(":", 1)[1])
    return [Path(re.sub(r"\\([\s#])", r"\1", word).replace("$$", "$")) for word in words]


def _link_depfile(depfile, darwin):
    if darwin:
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
    """Yield selected input paths and reject unknown GNU/LLD trace formats.

    Spaces belong to a filename. GNU's second --trace includes archive members
    as (archive)member; LLD prints archive(member). Thin members are real inputs,
    unlike embedded members of an ordinary archive. Only known staging files
    may disappear before the driver returns.
    """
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
            yield direct
            continue
        if not pairs and direct.resolve().is_relative_to(temporary):
            continue
        if len(archives) != 1:
            raise ValueError(f"unsupported linker input trace: {name!r}")
        archive, member, kind = archives[0]
        yield archive
        if kind == b"!<thin>\n":
            member = archive.parent / member
            if member.is_file():
                yield member
            elif not member.resolve().is_relative_to(temporary):
                raise ValueError(f"missing thin archive input in linker trace: {name!r}")


class LinkerInputs:
    """Ask the target linker which persistent files it selected."""

    def __init__(self, *, darwin):
        self.darwin = darwin

    def flags(self, binary):
        if self.darwin:
            return ["-Xlinker", "-dependency_info", "-Xlinker", f"{binary}.ld"]
        # GNU ld depfiles can omit archives. The second trace includes members.
        return ["-Xlinker", "--dependency-file", "-Xlinker", f"{binary}.ld",
                "-Xlinker", "--trace", "-Xlinker", "--trace"]

    def stdout(self, binary):
        return nullcontext() if self.darwin else Path(f"{binary}.trace").open("wb")

    def files(self, binary, cwd):
        # Keep the spelling of persistent paths so a retargeted symlink
        # invalidates the output. Temporary compiler inputs disappear after linking.
        temporary = binary.parent.resolve()
        paths = [cwd / p for p in _link_depfile(Path(f"{binary}.ld"), self.darwin)]
        if not self.darwin:
            paths.extend(_trace_dependencies(Path(f"{binary}.trace"), cwd=cwd, temporary=temporary))
        return [p for p in dict.fromkeys(paths) if not p.resolve().is_relative_to(temporary)]


def stamp(path):
    s = os.stat(path)
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


def watched_inputs(paths):
    """Watch missing import candidates at their first existing ancestor."""
    watched = set()
    for path in map(Path, paths):
        if path.exists():
            watched.add(path)
            continue
        # A dangling symlink can be replaced or acquire a target elsewhere.
        for candidate in {path, Path(os.path.realpath(path))}:
            while not candidate.exists():
                candidate = candidate.parent
            watched.add(candidate)
    return sorted(watched)


def file_stamps(paths):
    return {str(p): stamp(p) for p in paths}


def files_current(files, *, lookup=stamp):
    """Check recorded inputs without building a second index of their stamps."""
    try:
        return all(lookup(path) == saved for path, saved in files.items())
    except (FileNotFoundError, NotADirectoryError):
        return False


def publish(path, data, *, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        try:
            f.write(data)
            if executable:
                os.fchmod(f.fileno(), 0o700)
            f.close()
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


def publish_if_changed(path, data):
    try:
        if path.read_bytes() == data:
            return False
    except FileNotFoundError:
        pass
    publish(path, data)
    return True


def replace_if_changed(path, fresh):
    """Install a staged binary with its permissions, keeping equal outputs in place."""
    if not path.exists() or fresh.read_bytes() != path.read_bytes():
        fresh.replace(path)


@contextmanager
def locked(output):
    """Serialize publishers of one named product, including its intermediates."""
    locks = output.parent / '.vive'
    locks.mkdir(parents=True, exist_ok=True)
    with (locks / (output.name + '.lock')).open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def current(receipt, recipe, *, lookup=stamp):
    try:
        old = json.loads(receipt.read_bytes())
        return (old['recipe'] == recipe
                and files_current(old['files'], lookup=lookup)
                and all(not os.path.exists(p) if target is None else os.path.realpath(p) == target
                        for p, target in old['bindings'].items()))
    except (FileNotFoundError, NotADirectoryError):
        return False


def capture_inputs(inputs, started_ns, *, sources=()):
    """Snapshot a completed step's inputs before publishing its products."""
    links = {}
    try:
        files = file_stamps(inputs)
        for path in sources:
            try:
                files[path] = stamp(path)
                links[path] = os.path.realpath(path)
            except (FileNotFoundError, NotADirectoryError):
                links[path] = None
        # A removed input can look like an absent import candidate. Retry if
        # its parent changed during the check. On later builds only the
        # candidate matters, so sibling edits and in-place outputs stay cheap.
        absent = (p for p, target in links.items() if target is None)
        if any(p.stat().st_ctime_ns >= started_ns for p in watched_inputs(absent)):
            return None
    except (FileNotFoundError, NotADirectoryError):
        return None
    if any(s[-1] >= started_ns for s in files.values()):
        return None
    return files, links


def remember(receipt, recipe, inputs, outputs):
    """Record completed products. Retry next build if an input changed during this one."""
    if inputs is None:
        receipt.unlink(missing_ok=True)
        return
    files, links = inputs
    files.update(file_stamps(outputs))
    publish(receipt, json.dumps(dict(recipe=recipe, files=files, bindings=links)).encode())
