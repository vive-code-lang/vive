"""Build the three original deque policies and the four matched shipping controls."""
from pathlib import Path
import fcntl
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.stdlib.public_core import git_files, value_compiler

ISSUER = "b7e2a5b7a1dcb33a0a1bc5a50a6e776e04e5f087"
POLICIES = {"logical": "579039fb3020ae29c83b82fbe61b26b49e833121",
            "runs": "066b5d9a33d0a5c652963dd0a6b196cec244fa2b",
            "hoisted": "ba043c5775bc7a457bf60e9d9792a369bba75fc2"}
SHIPPING = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
            "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
KINDS = ("search_word", "search_owner")
LAYOUTS = ("clock-first", "kernel-first")
PORT = Path("core/bench/deque-search")
DRIVER = Path("core/bench/owned-vector")
SOURCE_PATHS = [str(PORT / name) for name in ("workload.vive", "clock.rs", "measure.py")]
SOURCE_PATHS += ["core/std/" + name + ".vive" for name in ("compaction", "deque_search", "owned_deque", "owned_vector")]
SOURCE_PATHS += [str(DRIVER / name) for name in ("driver.c", "alloc_audit.c", "paired_lifecycle.py")]
SOURCE_PATHS += ["core/bench/btree-into/sample_clear.py", "core/bench/algorithms/measure.py"]


def run(*args, cwd=None):
    subprocess.run(list(map(str, args)), cwd=cwd, check=True)


def original_sources(repo, directory):
    logical = directory / "logical"
    paths = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", "--name-only", ISSUER,
                                     "--", *SOURCE_PATHS], text=True).splitlines()
    git_files(repo, ISSUER, paths, logical)
    run("git", "apply", "--whitespace=nowarn", HERE / "controls/logical.patch", cwd=logical)
    sources = {"logical": logical}
    for role, patch in (("runs", "anchored"), ("hoisted", "hoisted")):
        sources[role] = directory / role
        shutil.copytree(logical, sources[role])
        run("git", "apply", "--whitespace=nowarn", HERE / "controls" / (patch + ".patch"), cwd=sources[role])
    return sources


def link(args, output):
    sources = original_sources(args.repo, output / "inputs")
    driver = sources["logical"] / DRIVER
    cache = args.cache / "issuers"
    old_core = value_compiler(args.repo, ISSUER, cache, args.lake, args.historical_core, ("nativeC",))
    cores = dict.fromkeys(POLICIES, old_core)
    for role, revision in SHIPPING.items():
        cores[role] = value_compiler(args.repo, revision, cache, args.lake, getattr(args, role + "_core"), ("nativeC",))
        sources[role] = output / "inputs" / role
        git_files(args.repo, revision, ["core/std", str(PORT / "workload.vive")], sources[role])
    rust_version = subprocess.check_output([args.rustc, "--version"], text=True).strip()
    if " 1.88.0 " not in rust_version:
        raise ValueError("The captured Rust control requires Rust 1.88.0. Select it with --rustc.")
    cflags = ["-O3", "-std=c11", "-march=x86-64-v3"]
    run(args.rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Ctarget-cpu=x86-64-v3",
        "-Cpanic=abort", sources["logical"] / PORT / "clock.rs", "-o", output / "rust.a")
    run(args.cxx, "-O3", "-std=c++20", "-march=x86-64-v3",
        "-I", ROOT / "benchmarks/cases/stdlib/queues/std_queue_common",
        "-c", HERE / "control.cpp", "-o", output / "cpp.o")
    run(args.cc, *cflags, "-c", driver / "alloc_audit.c", "-o", output / "audit.o")
    for kind in KINDS:
        objects = {"rust": output / "rust.a", "cpp": output / "cpp.o"}
        for role, core in cores.items():
            unit = output / (role + "-" + kind + ".c")
            with unit.open("wb") as stream:
                subprocess.run([core / ".lake/build/bin/nativeC", "export", sources[role] / PORT / "workload.vive",
                                kind, "vive_" + kind], stdout=stream, check=True)
            objects[role] = unit.with_suffix(".o")
            run(args.cc, *cflags, "-I", core / "runtime", "-DVIVE_OBSERVE=0", "-c", unit, "-o", objects[role])
            run(args.cc, *cflags, "-I", core / "runtime", "-DVIVE_OBSERVE=0", "-DKERNEL=vive_" + kind,
                '-DSUBJECT="' + str(unit) + '"', HERE / "refusals.c", "-o", output / (kind + "-" + role + "-refusals"))
        for role, obj in objects.items():
            symbol = ("vive_" if role in cores else "run_") + kind
            name = kind + "-" + role
            driver_obj = output / (name + "-driver.o")
            run(args.cc, *cflags, "-DKERNEL=" + symbol, "-c", driver / "driver.c", "-o", driver_obj)
            linker = args.cxx if role == "cpp" else args.cc
            for layout, order in zip(LAYOUTS, ((driver_obj, obj), (obj, driver_obj))):
                run(linker, "-Wl,-u," + symbol, *order, "-pthread", "-lm", "-ldl", "-o", output / (name + "-" + layout))
            audit_driver = output / (name + "-audit-driver.o")
            run(args.cc, *cflags, "-DKERNEL=" + symbol, "-DOWNED_ALLOC_AUDIT=1", "-c", driver / "driver.c", "-o", audit_driver)
            run(linker, audit_driver, output / "audit.o", obj, "-pthread", "-lm", "-ldl", "-o", output / (name + "-audit"))
    metadata = dict(issuer=ISSUER, policies=POLICIES, shipping=SHIPPING, rust=rust_version, cflags=cflags,
                    cc=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                    cxx=subprocess.check_output([args.cxx, "--version"], text=True).splitlines()[0])
    (output / "build.json").write_text(json.dumps(metadata, indent=2) + "\n")


def prepare(args):
    if args.products:
        return args.products.absolute()
    args.cache.mkdir(parents=True, exist_ok=True)
    output = args.cache / "products"
    with (args.cache / "products.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (output / "build.json").is_file():
            with tempfile.TemporaryDirectory(dir=args.cache) as tmp:
                stage = Path(tmp) / "products"
                stage.mkdir()
                link(args, stage)
                stage.rename(output)
    return output
