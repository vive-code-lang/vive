"""Build the migration observer from a Git snapshot of the last source draft."""
import fcntl
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "909abda2d8ebb2e030e574c51fc78ad12e47ee42"
TARGET = """
[[lean_exe]]
name = "observe491"
root = "Observe"
moreLeancArgs = ["-Dlean_initialize=lean_initialize_runtime_module"]
"""


def prepare(directory: Path):
    """Populate a disposable, isolated directory. Keep the current compiler untouched."""
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "archive", REVISION, "core", "surface/std"],
                       cwd=ROOT, check=True, stdout=archive)
        archive.seek(0)
        subprocess.run(["tar", "xf", "-"], stdin=archive, cwd=directory, check=True)
    traces = sorted((HERE / "traces").glob("*.diff"))
    # Apply at the extracted root even in an ignored subdirectory of the checkout.
    subprocess.run(["git", "--work-tree=.", "apply", *traces], cwd=directory, check=True)
    files = set()
    for diff in traces:
        for row in diff.read_text().splitlines():
            if row.startswith("+++ b/") and row.endswith(".lean"):
                files.add(directory / row[6:])
    for file in files:
        source = file.read_text()
        if "import Lean.Data.Json\n" not in source:
            file.write_text("import Lean.Data.Json\n" + source)
    core = directory / "core"
    with (core / "lakefile.toml").open("a") as manifest:
        manifest.write(TARGET)
        for src in sorted(HERE.glob("*.lean")):
            shutil.copyfile(src, core / src.name)
            if src.stem != "Observe":
                manifest.write(f'\n[[lean_lib]]\nname = "{src.stem}"\n')


def observer(*, lake="lake"):
    """Reuse Lake's cache when the checked-in migration reader changes."""
    directory = ROOT / ".research-cache" / "draft491"
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / "observer.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return _refresh(directory, lake)


def _refresh(directory, lake):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD:scripts/migrate491"], cwd=ROOT)
    stamp = directory / "observer-revision"
    if stamp.exists():
        previous = stamp.read_bytes()
        if previous == revision:
            return directory
        # The rest of the Python migrator runs outside the draft build.
        changed = subprocess.run(["git", "diff", "--quiet", previous.strip(), revision.strip(),
                                  "--", "build.py", "*.lean", "traces"], cwd=ROOT, stderr=subprocess.DEVNULL)
        if changed.returncode == 0:
            stamp.write_bytes(revision)
            return directory
    stamp.unlink(missing_ok=True)
    print("Building the draft 491 migration reader.", file=sys.stderr)
    prepare(directory)
    subprocess.run([lake, "-q", "build", "observe491", "surfaceCompiler"],
                   cwd=directory / "core", stdout=sys.stderr, check=True)
    stamp.write_bytes(revision)
    return directory
