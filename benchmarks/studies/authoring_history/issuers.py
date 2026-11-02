"""Prepare the original Core compiler from its public base and recorded source delta."""
import fcntl
import gzip
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
FILES = ("LICENSE", "NOTICE", "core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lakefile.toml",
         "core/lake-manifest.json", "core/lean-toolchain", "core/runtime", "core/std")


def original_core(cache, name, base, patches=(), lake="lake", existing=None):
    if existing:
        return Path(existing).resolve()
    directory = Path(cache).resolve() / name
    core = directory / "core"
    directory.parent.mkdir(parents=True, exist_ok=True)
    with (directory.parent / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (directory / "revision").is_file():
            with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
                temp = Path(tmp)
                source = temp / "source"
                source.mkdir()
                available = set(subprocess.check_output(["git", "-C", ROOT, "ls-tree", "-r", "--name-only", base],
                                                        text=True).splitlines())
                paths = [p for p in FILES if p in available or any(name.startswith(p + "/") for name in available)]
                archive = temp / "source.tar"
                subprocess.run(["git", "-C", ROOT, "archive", "--output", archive, base, *paths], check=True)
                subprocess.run(["tar", "-xf", archive, "-C", source], check=True)
                for patch in patches:
                    subprocess.run(["git", "apply", "--whitespace=nowarn", "-"], cwd=source,
                                   input=gzip.decompress(Path(patch).read_bytes()), check=True,
                                   env={**os.environ, "GIT_CEILING_DIRECTORIES": str(temp)})
                (source / "revision").write_text(name + "\n")
                source.rename(directory)
        if not (core / ".lake/build/bin/nativeC").is_file():
            subprocess.run([lake, "build", "nativeC"], cwd=core, stdout=sys.stderr, check=True)
    return core
