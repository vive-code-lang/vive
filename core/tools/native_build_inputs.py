"""File dependencies for native build steps in a persistent output directory."""
from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import re
import tempfile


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
                and all(lookup(p) == s for p, s in old['files'].items())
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
