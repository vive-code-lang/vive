"""Build a public, revision-specific Core exporter for stdlib history studies."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "benchmarks/studies/core/footprints"))
from objects import git_files


def run(argv, **kwargs):
    child = subprocess.run(argv, text=True, capture_output=True, **kwargs)
    if child.returncode:
        raise RuntimeError((list(map(str, argv)), child.returncode, child.stdout[-300:], child.stderr[-1800:]))
    return child.stdout


def value_compiler(repo, revision, cache, lake, supplied, targets=("nativeC", "vive")):
    core = supplied.resolve() if supplied else cache / "issuers" / revision / "core"
    if not all((core / ".lake/build/bin" / name).is_file() for name in targets):
        if not (core / "lakefile.toml").is_file():
            git_files(repo, revision, ["core/Vive", "core/Vive.lean", "core/NativeMain.lean",
                      "core/FrontendMain.lean", "core/lakefile.toml", "core/lake-manifest.json",
                      "core/lean-toolchain", "core/runtime", "core/std"], core.parent)
        run([lake, "build", *targets], cwd=core)
    return core
