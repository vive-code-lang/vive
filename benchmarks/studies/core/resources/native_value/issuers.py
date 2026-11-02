"""Prepare the original Core value ABI and Rust-declaration issuers from their public base."""
import argparse
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch, compiler_cache
PINS = json.loads((HERE / "pins.json").read_text())
DEFAULT = Path(tempfile.gettempdir()) / "vive-native-value-issuers"


def archive(revision, paths, dest):
    with subprocess.Popen(["git", "archive", revision, "--", *paths], cwd=ROOT, stdout=subprocess.PIPE) as git:
        with tarfile.open(fileobj=git.stdout, mode="r|") as tree:
            tree.extractall(dest, filter="data")
        if git.wait():
            raise RuntimeError(f"Could not export public source {revision}")


def compiler_root(work, base_source=None):
    return compiler_cache(work, 'native-value', ('value', 'binding'), base_source)


def prepare(work=DEFAULT, jobs=4, base_source=None):
    work = compiler_root(work, base_source)
    work.mkdir(parents=True, exist_ok=True)
    binaries = {name: work / name / "nativeC" for name in ("value", "binding")}
    if all(p.is_file() and (p.parent / "runtime/values.h").is_file() for p in binaries.values()):
        return binaries
    with tempfile.TemporaryDirectory(prefix="core-", dir=work) as scratch:
        checkout = Path(scratch)
        if base_source:
            shutil.copytree(Path(base_source) / "core", checkout / "core")
        else:
            rev = PINS["public_base"]
            paths = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", rev, "core"], cwd=ROOT, text=True)
            selected = [path for path in paths.splitlines() if path.endswith(".lean") or path.startswith(("core/std/", "core/runtime/"))
                        or Path(path).name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
            archive(rev, selected, checkout)
        for name, binary in binaries.items():
            patch = lzma.decompress((HERE / "history" / (name + ".patch.xz")).read_bytes())
            apply_patch(checkout, patch)
            binary.parent.mkdir(exist_ok=True)
            if not binary.is_file():
                subprocess.run(["lake", "build", "nativeC"], cwd=checkout / "core", check=True,
                               env=os.environ | {"LEAN_NUM_THREADS": str(jobs)})
                shutil.copy2(checkout / "core/.lake/build/bin/nativeC", binary)
            shutil.copytree(checkout / "core/runtime", binary.parent / "runtime", dirs_exist_ok=True)
    return binaries


def application(work, supplied=None):
    if supplied:
        return Path(supplied).resolve()
    app = work / "application"
    if not app.exists():
        with tempfile.TemporaryDirectory(dir=work) as scratch:
            stage = Path(scratch) / "application"
            stage.mkdir()
            archive(PINS["application"], ["ports/defradb/cid_parse", "ports/ffmpeg/av1_obu", "core/std"], stage)
            stage.rename(app)
    return app


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=DEFAULT)
    p.add_argument("--base-source", type=Path)
    p.add_argument("--jobs", type=int, default=4)
    a = p.parse_args()
    print(prepare(a.out, a.jobs, a.base_source))
