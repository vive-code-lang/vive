"""Build the checked shared-slice endpoint workers and their independent controls."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.build import lake_for
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

INPUTS = HERE / "source"
ORIGINAL = "7c01d65aa36382b7ad78dc988e228baba9d17a4a"
PINS = {
    "historical": "5616ea4abc0517d36bb0bfddaf5d8c6fdef90e56",
    "before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
    "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd",
}
CLIENT = "core/bench/slice-match/probe.vive"
RESOLVER = "core/bench/slice-match/query-only/Worker.lean"
LIBRARIES = ("compaction", "owned_vector", "slice", "slice_match")
WORKERS = {"FIRST": "slice_first", "LAST": "slice_last", "EMPTY": "slice_is_empty"}
FLAGS = ["-O3", "-std=c11", "-march=x86-64-v3"]


def call(*argv, cwd=None):
    p = subprocess.run(list(map(str, argv)), cwd=cwd, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{p.stderr or p.stdout}")
    return p.stdout


def source(repo, cache, *, unified=False):
    target = cache / "sources" / (ORIGINAL + ("-unified" if unified else ""))
    with issuer_lock(target):
        if not target.is_dir():
            with tempfile.TemporaryDirectory(dir=target.parent) as directory:
                stage = Path(directory) / "tree"
                stage.mkdir()
                archive(repo, PINS["historical"],
                        [CLIENT, "core/runtime", *[f"core/std/{name}.vive" for name in LIBRARIES]], stage)
                apply_patch(stage, INPUTS / "endpoints.patch")
                if unified:
                    # Storage is built into the unified frontend. Preserve each checked operation.
                    for path in stage.rglob("*.vive"):
                        path.write_text(path.read_text().removeprefix("import storage\n"))
                stage.rename(target)
    return target


def checked(args, role, root, directory):
    revision = PINS[role]
    core = args.issuers.get(role) or prepare_core(args.repo, args.cache / "compilers", revision)
    lake = lake_for(core, args.lake)
    compiler = core / ".lake/build/bin/nativeC"
    if not compiler.is_file():
        with issuer_lock(compiler):
            if not compiler.is_file():
                call(lake, "build", "nativeC", cwd=core)
    worker = directory / "Worker.lean"
    worker.write_text(call("git", "-C", args.repo, "show", f"{revision}:{RESOLVER}"))
    probe = (source(args.repo, args.cache, unified=True) if role == "after" else root) / CLIENT
    unit = call(compiler, "export", probe, "match_trace", "vive_match")
    (directory / "unit.c").write_text(unit)
    names = {macro: call(lake, "env", "lean", "--run", worker, probe, "match_trace", procedure,
                         cwd=core).strip() for macro, procedure in WORKERS.items()}
    defines = [f"-D{macro}(view,result)={symbol}(*(view),(result))" if f"{symbol}(const vv_slice a0," in unit
               else f"-D{macro}={symbol}" for macro, symbol in names.items()]
    obj = directory / "worker.o"
    call(args.cc, *FLAGS, "-I", core / "runtime", "-I", directory,
         *defines, "-c", INPUTS / "adapter.c", "-o", obj)
    return obj, {"issuer": revision, "checked_source": ORIGINAL, "workers": names}


def program(args, role, root):
    target = args.cache / "programs" / role
    with issuer_lock(target):
        manifest = target / "build.json"
        if manifest.is_file():
            return json.loads(manifest.read_text())
        target.mkdir(parents=True, exist_ok=True)
        driver = target / "driver.o"
        call(args.cc, *FLAGS, "-I", root / "core/runtime", "-c", INPUTS / "driver.c", "-o", driver)
        if role in PINS:
            obj, details = checked(args, role, root, target)
        elif role == "rust":
            obj = target / "stock.a"
            call(args.rustc, "--crate-type=staticlib", "--edition=2021", "-Copt-level=3",
                 "-Ctarget-cpu=x86-64-v3", "-Cpanic=abort", INPUTS / "stock.rs", "-o", obj)
            details = {"rust": call(args.rustc, "--version").strip()}
        else:
            obj = target / "stock.o"
            call(args.cxx, "-O3", "-std=c++20", "-march=x86-64-v3", "-c", INPUTS / "stock.cpp", "-o", obj)
            details = {"clang_cpp": call(args.cxx, "--version").splitlines()[0]}
        call(args.cc, driver, obj, "-lm", "-ldl", "-lpthread", "-o", target / "query")
        record = {"role": role, "cc": call(args.cc, "--version").splitlines()[0], **details}
        manifest.write_text(json.dumps(record, indent=2) + "\n")
    return record
