"""Compile Vive programs with the installed toolchain."""
from collections.abc import Mapping, Sequence
from pathlib import Path
import os
import sys

_ROOT = Path(__file__).resolve().parent
compiler = _ROOT / "libexec/vive/bin/compiler"
runtime = _ROOT / "runtime"
stdlib = _ROOT / "std"
cmake = _ROOT / "Vive.cmake"


def _licenses():
    from importlib.metadata import distribution
    wheel = distribution("vive-compiler")
    return wheel.locate_file(f"vive_compiler-{wheel.version}.dist-info/licenses")


def _package(*args):
    # Keep the package driver's private modules and overrides out of the caller.
    return ([sys.executable, "-I", _ROOT / "tools/packages/build.py", *args],
            dict(os.environ, VIVE_PACKAGE_CORE=str(compiler)))


def _run(command, env=None) -> str:
    # The CLI execs the compiler directly. Load build dependencies only
    # when a Python caller requests a build or export.
    import subprocess

    try:
        return subprocess.run(command, env=env, check=True, capture_output=True, text=True).stdout
    except subprocess.CalledProcessError as error:
        if error.stderr:
            error.add_note(error.stderr.rstrip("\n"))
        raise


def _package_report(*args) -> dict:
    import json

    return json.loads(_run(*_package(*args)))


def _cache_options(cache, cache_key, reuse_from, seed_from):
    for flag, value in (("--cache", cache), ("--cache-key", cache_key),
                        ("--reuse-from", reuse_from), ("--seed-from", seed_from)):
        if value is not None:
            yield flag
            yield value


def build(project: str | Path, output: str | Path, *, kind: str = "shared",
          cache: str | Path | None = None, cache_key: str | None = None,
          cc: str | None = None, cflags: Sequence[str] = (),
          header: str | Path | None = None, reuse_from: str | Path | None = None,
          seed_from: str | Path | None = None) -> dict:
    """Build a library and return its report. Use reuse_from for a read-only cache trial."""
    args = ["build", project, "--kind", kind, "-o", output]
    args.extend("--cflag=" + flag for flag in cflags)
    args.extend(_cache_options(cache, cache_key, reuse_from, seed_from))
    for option, value in (("--cc", cc), ("--header", header)):
        if value is not None:
            args.extend((option, value))
    return _package_report(*args)


def export_package(project: str | Path, directory: str | Path, *,
                   cache: str | Path | None = None, cache_key: str | None = None,
                   reuse_from: str | Path | None = None, seed_from: str | Path | None = None) -> dict:
    """Emit package.h and C units for manifest exports. Return units, runtime and inputs."""
    options = _cache_options(cache, cache_key, reuse_from, seed_from)
    return _package_report("emit", project, "-o", directory, *options)


def build_extension(project: str | Path, output: str | Path, *, prefix: str = "PY",
                    cache: str | Path | None = None, cc: str | None = None,
                    cflags: Sequence[str] = (), ldflags: Sequence[str] = ()) -> Path:
    """Link a Surface module for the current CPython. Give output its importable filename."""
    import sysconfig
    import tempfile

    output = Path(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    cc = cc or os.environ.get("CC", "clang")
    flags = ["-fvisibility=hidden", "-I" + sysconfig.get_path("include"), *cflags]
    darwin = ["-undefined", "dynamic_lookup"] if sys.platform == "darwin" else []
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        library = work / "workers.a"
        build(project, library, kind="static", header=work / "package.h",
              cc=cc, cflags=flags, cache=cache)
        module = work / "extension.so"
        _run([cc, "-std=c11", "-O3", "-shared", "-fPIC", *flags, *darwin,
              "-I", work, "-I", runtime, "-I", _ROOT, "-DVIVE_PY_PREFIX=" + prefix,
              "-x", "c", _ROOT / "packages/cpython/module.h", "-x", "none", library,
              *ldflags, "-pthread", "-lm", "-o", module])
        module.replace(output)
    return output


def export(source: str | Path, symbols: Mapping[str, str], directory: str | Path) -> dict:
    """Emit a batch of procedure → C symbol pairs. Return declarations and dependencies."""
    import json
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "interface.json"
        _run([compiler, "export-many", "--interface", manifest, source, directory,
              *(arg for pair in symbols.items() for arg in pair)])
        return json.loads(manifest.read_text())
