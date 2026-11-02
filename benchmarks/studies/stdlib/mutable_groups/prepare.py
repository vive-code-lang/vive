"""Reissue the historical adjacent-group visitors and their original Rust callers."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SELECTED = "8cb65a788aa7578ab5f64380bd519999200d35c7"
JOINED = "joined-adjacent-region-cost"
PREVIOUS = "adjacent-borrowed-region-cost"
FIXED = "predicate-shared-range-cost"
SOURCES = json.loads((HERE / "sources.json").read_text())
TRACE_SOURCES = {
    "groups": (JOINED, "joined-adjacent"),
    "splits": ("predicate-selected-cost", "predicate-selected"),
    "takes": ("edge-current-cost", "edge-current"),
}
SOURCE_PATHS = (
    "core/std", "core/bench/slice-split/mutable", "core/bench/owned-vector/owner_trace.h",
    "core/bench/typed-slice-loans/lexical/rotation_meter.c",
)


def call(argv, **kwargs):
    return subprocess.run(argv, check=True, **kwargs)


def stage(cache, name, revision, paths, patch=None):
    dest = cache / "sources" / name
    if dest.is_dir():
        return dest / "core"
    dest.parent.mkdir(parents=True, exist_ok=True)
    history = ROOT
    if subprocess.run(["git", "-C", ROOT, "cat-file", "-e", revision + "^{commit}"],
                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        history = cache / "public-history.git"
        if not history.is_dir():
            call(["git", "init", "--quiet", "--bare", history])
        remote = subprocess.check_output(["git", "-C", ROOT, "remote", "get-url", "origin"], text=True).strip()
        call(["git", "-C", history, "fetch", "--quiet", "--no-tags", "--depth=1", remote, revision])
    with tempfile.TemporaryDirectory(dir=dest.parent) as scratch, tempfile.TemporaryFile() as tape:
        tree = Path(scratch) / "source"
        tree.mkdir()
        call(["git", "-C", history, "archive", revision, *paths], stdout=tape)
        tape.seek(0)
        call(["tar", "-xf", "-", "-C", tree], stdin=tape)
        if patch:
            call(["patch", "--quiet", "-p1", "-i", patch], cwd=tree)
        tree.rename(dest)
    return dest / "core"


def inputs(cache, name):
    origin = SOURCES[name]
    paths = (*SOURCE_PATHS, "core/bench/slice-chunks/mutable") if name == FIXED else SOURCE_PATHS
    patch = HERE / origin["patch"] if "patch" in origin else None
    return stage(cache, name, origin.get("base", origin["source"]), paths, patch)


def compiler(cache, lake):
    core = stage(cache, "issuer-selected", SELECTED, ("core",))
    binary = core / ".lake/build/bin/nativeC"
    if not binary.is_file():
        executable = shutil.which(lake) or lake
        env = os.environ.copy()
        env["PATH"] = str(Path(executable).resolve().parent) + os.pathsep + env["PATH"]
        call([executable, "build", "nativeC"], cwd=core, env=env)
    return core, binary


def emit(binary, entry, proc, symbol, output, trusted=False):
    args = [binary, "export", entry, proc, symbol]
    if trusted:
        args += ["--trust-foreign-module", entry]
    with output.open("wb") as source:
        call(args, stdout=source)


def build(cache, name, cc, rustc, lake):
    product = cache / "products" / name
    client = product / "client"
    if client.is_file():
        return client
    source = inputs(cache, name)
    issuer, native = compiler(cache, lake)
    if name == FIXED:
        fixture, unit, proc, symbol = source / "bench/slice-chunks/mutable", "chunks", "chunk_words", "vive_chunk_words"
    else:
        fixture, unit, proc, symbol = source / "bench/slice-split/mutable", "split", "split_words", "vive_split_words"
    product.mkdir(parents=True, exist_ok=True)
    emitted = product / (unit + ".c")
    obj = product / (unit + ".o")
    emit(native, fixture / "measure.vive", proc, symbol, emitted, trusted=True)
    flags = ["-O3", "-march=x86-64-v3", "-std=c11", "-I", issuer / "runtime"]
    call([cc, *flags, "-c", emitted, "-o", obj])
    marker = source / "bench/typed-slice-loans/lexical/rotation_meter.c"
    call([cc, *flags, "-c", marker, "-o", product / "meter.o"])
    call(["ar", "rcs", product / ("lib" + unit + ".a"), obj, product / "meter.o"])
    call([rustc, "--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3",
          fixture / "measure.rs", "-L", product, "-l", "static=" + unit, "-o", client])
    return client


def trace_clients(cache, family, cc, rustc, lake):
    role, prefix = TRACE_SOURCES[family]
    source = inputs(cache, role)
    issuer, native = compiler(cache, lake)
    fixture = source / "bench/slice-split/mutable"
    for name, entry, proc, symbol, driver, stock in (
        ("words", "probe.vive", "split_history", "vive_split", "native.c", "stock.rs"),
        ("owners", "owners.vive", "owner_split", "vive_owner_split", "owners.c", "owners.rs"),
    ):
        dest = cache / "products" / (prefix + "-" + name)
        if not (dest / "release").is_file() or not (dest / "rust").is_file():
            dest.mkdir(parents=True, exist_ok=True)
            emit(native, fixture / entry, proc, symbol, dest / "unit.c")
            call([cc, "-O3", "-std=c11", "-I", dest, "-I", issuer / "runtime", fixture / driver,
                  "-o", dest / "release"])
            call([rustc, "--edition=2021", "-O", fixture / stock, "-o", dest / "rust"])
        yield name, dest
