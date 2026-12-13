"""Build the migration observer from a Git snapshot of the last source draft."""
import argparse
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
    files = set()
    for diff in sorted((HERE / "traces").glob("*.diff")):
        subprocess.run(["patch", "-f", "-F", "0", "-p1", "-i", diff],
                       cwd=directory, stdout=sys.stderr, check=True)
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


def build(directory: Path):
    directory.mkdir(parents=True)
    prepare(directory)
    subprocess.run(["lake", "build", "observe491", "surfaceCompiler"],
                   cwd=directory / "core", stdout=sys.stderr, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new directory for the draft compiler")
    build(parser.parse_args().directory.resolve())
