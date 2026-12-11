"""File dependencies for native build steps in a persistent output directory."""
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import re
import shlex
import tempfile


def compiler_environment():
    keys = ("CPATH", "C_INCLUDE_PATH", "SDKROOT", "DEVELOPER_DIR",
            "MACOSX_DEPLOYMENT_TARGET", "SOURCE_DATE_EPOCH", "ZERO_AR_DATE")
    return {key: os.environ.get(key) for key in keys}


def linker_environment():
    return {key: os.environ[key] for key in ("LIBRARY_PATH", "LD_RUN_PATH") if key in os.environ}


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
            try:
                pending.extend(shlex.split(path.read_text()))
            except FileNotFoundError:
                # Mach-O loader paths can look like response files.
                if arg.partition("/")[0] in ("@rpath", "@loader_path", "@executable_path"):
                    continue
                return None
            except (OSError, UnicodeError, ValueError):
                # Let the driver interpret spellings we cannot track.
                return None
            files.add(path)
    return sorted(files)


def read_dependencies(path):
    """Read the inputs of the first compiler depfile rule, relative to the build cwd."""
    rule = path.read_text().replace("\\\n", " ").split("\n", 1)[0]
    words = re.findall(r"(?:\\.|[^\s\\])+", rule.split(":", 1)[1])
    return [Path(re.sub(r"\\([\s#])", r"\1", word).replace("$$", "$")) for word in words]


def stamp(path):
    s = os.stat(path)
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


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
                and all(os.path.realpath(p) == target for p, target in old['bindings'].items()))
    except (FileNotFoundError, NotADirectoryError):
        return False


def remember(receipt, recipe, inputs, outputs, started_ns, *, bindings=()):
    """Record completed products. Retry next build if an input changed during this one."""
    try:
        files = file_stamps(inputs)
    except (FileNotFoundError, NotADirectoryError):
        receipt.unlink(missing_ok=True)
        return
    if any(s[-1] >= started_ns for s in files.values()):
        receipt.unlink(missing_ok=True)
        return
    files.update(file_stamps(outputs))
    links = {str(p): os.path.realpath(p) for p in bindings}
    publish(receipt, json.dumps(dict(recipe=recipe, files=files, bindings=links)).encode())
