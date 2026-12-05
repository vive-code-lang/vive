"""Compile Vive programs with the installed toolchain."""
from collections.abc import Mapping, Sequence
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

_ROOT = Path(__file__).resolve().parent
compiler = _ROOT / "libexec/vive/bin/compiler"
runtime = _ROOT / "runtime"
stdlib = _ROOT / "std"
cmake = _ROOT / "Vive.cmake"


def _package(*args):
    # Keep the package driver's private modules and overrides out of the caller.
    return ([sys.executable, "-I", _ROOT / "tools/packages/build.py", *args],
            dict(os.environ, VIVE_PACKAGE_CORE=str(compiler)))


def build(project: str | Path, output: str | Path, *, kind: str = "shared",
          cache: str | Path | None = None, cc: str | None = None, cflags: Sequence[str] = (),
          header: str | Path | None = None, seed_from: str | Path | None = None) -> dict:
    """Build an exported library. Reuse the package cache and return the build report."""
    args = ["build", project, "--kind", kind, "-o", output]
    args.extend("--cflag=" + flag for flag in cflags)
    for option, value in (("--cc", cc), ("--cache", cache), ("--header", header),
                          ("--seed-from", seed_from)):
        if value is not None:
            args.extend((option, value))
    command, env = _package(*args)
    return json.loads(subprocess.run(command, env=env, check=True, capture_output=True, text=True).stdout)


def export_package(project: str | Path, directory: str | Path, *,
                   cache: str | Path | None = None, reuse_from: str | Path | None = None,
                   seed_from: str | Path | None = None) -> dict:
    """Emit package.h and C units for manifest exports. Return units, runtime and inputs."""
    options = [] if cache is None else ["--cache", cache]
    if reuse_from is not None:
        options.extend(("--reuse-from", reuse_from))
    if seed_from is not None:
        options.extend(("--seed-from", seed_from))
    command, env = _package("emit", project, "-o", directory, *options)
    return json.loads(subprocess.run(command, env=env, check=True, capture_output=True, text=True).stdout)


def export(source: str | Path, symbols: Mapping[str, str], directory: str | Path) -> dict:
    """Emit a batch of procedure → C symbol pairs. Return declarations and dependencies."""
    with tempfile.TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "interface.json"
        subprocess.run([compiler, "export-many", "--interface", manifest, source, directory,
                        *(arg for pair in symbols.items() for arg in pair)],
                       check=True, capture_output=True, text=True)
        return json.loads(manifest.read_text())
