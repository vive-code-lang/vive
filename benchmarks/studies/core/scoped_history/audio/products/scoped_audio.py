"""Source preparation and process helpers for the scoped audio receivers."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
PINS = json.loads((HERE / "sources.json").read_text())
STREAMS = [(bits, taps, linear) for bits in (16, 32) for taps in (16, 64) for linear in (0, 1)]
DIRECT = sorted(
    path.stem.removeprefix("swr_fir_integer-")
    for path in (HERE / "fixtures").glob("swr_fir_integer-*.bin")
)
HISTORICAL = ("parent", "production", "null", "vive", "rust", "cpp")


def run(argv, *, cwd=None, env=None):
    command = [str(value) for value in argv]
    result = subprocess.run(command, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        details = (result.stdout + "\n" + result.stderr).strip()[-3500:]
        raise RuntimeError(f"{' '.join(command)}\n{details}")
    return result.stdout


@contextmanager
def source_directory(destination):
    """Publish a prepared source tree only when every file is in place."""
    with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
        stage = Path(temporary) / "source"
        stage.mkdir()
        yield stage
        stage.rename(destination)


def git_export(revision, paths, destination):
    argv = ["git", "archive", revision, "--", *paths]
    with subprocess.Popen(argv, cwd=ROOT, stdout=subprocess.PIPE) as git:
        with tarfile.open(fileobj=git.stdout, mode="r|") as archive:
            archive.extractall(destination, filter="data")
        if git.wait():
            raise RuntimeError(f"Could not export public Git revision {revision}")


def application(work, supplied=None):
    if supplied:
        return Path(supplied).resolve()
    dest = work / "application"
    if dest.is_dir():
        return dest
    revision = PINS["application"]
    names = run(["git", "ls-tree", "-r", "--name-only", revision, "ports", "core/std"], cwd=ROOT)
    paths = [
        name for name in names.splitlines()
        if name.endswith(".vive") or (
            name.startswith(("ports/ffmpeg/ffv1/", "ports/ffmpeg/avi/"))
            and name.endswith((".py", ".c", ".h"))
        )
    ]
    with source_directory(dest) as stage:
        git_export(revision, paths, stage)
    return dest


def unified_application(app, work):
    """The unified frontend accepts these checked procedures without the old import directive."""
    result = work / "unified-source"
    if result.is_dir():
        return result
    with source_directory(result) as stage:
        for source in app.rglob("*.vive"):
            dest = stage / source.relative_to(app)
            dest.parent.mkdir(parents=True, exist_ok=True)
            lines = source.read_text().splitlines(keepends=True)
            if any(line.strip() == "import storage" for line in lines):
                dest.write_text("".join(line for line in lines if line.strip() != "import storage"))
            else:
                shutil.copyfile(source, dest)
    return result


def export(binary, src, root, symbol, stdlib):
    env = os.environ | {"LEAN_NUM_THREADS": "1", "VIVE_STDLIB": str(stdlib)}
    return run([binary, "export", src, root, symbol], env=env)


def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n")
