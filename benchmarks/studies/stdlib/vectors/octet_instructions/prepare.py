"""Build the original marked clients from their named library and compiler revisions."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import archive, issuer_lock, prepare_core

BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
PACKED_PARENT = "258b54e5582e51937dae4a675499870df4ccbc9f"
PACKED = "73d7c7866cda17c6a4c84af748979d60a3bb2de3"
FRAME_ORACLE = "418ebbea0f4a859a4e90383ad9a0c714c7cdbeca:core/bench/utf8-mutate/measure.rs"
RUST_FLAGS = ["--edition=2021", "-C", "opt-level=3", "-C", "target-cpu=x86-64-v3"]
C_FLAGS = ["-O3", "-march=x86-64-v3"]


def command(argv, **kwargs):
    result = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(map(str, argv))}\n{result.stderr.decode(errors='replace')}")
    return result.stdout


def sources(repo, cache, revision, kind):
    family = "map" if kind == "map" else "append"
    target = cache / "sources" / family / revision
    with issuer_lock(target):
        if not target.is_dir():
            paths = ["core/std"]
            if family == "map":
                paths.extend(["core/bench/owned-octets", "core/bench/owned-collections/word_hash.rs"])
            else:
                paths.extend(["core/bench/utf8-mutate", "core/bench/utf8-owned-bytes/meter.c"])
                if revision.startswith("954e6dd43"):
                    paths.append("core/bench/owned-octets")
            with tempfile.TemporaryDirectory(dir=target.parent) as temp:
                stage = Path(temp) / "input"
                stage.mkdir()
                archive(repo, PACKED_PARENT if revision == PACKED else revision, paths, stage)
                if revision == PACKED:
                    apply_patch(stage, HERE.parent / "packed-append.patch")
                stage.rename(target)
    return target / "core"


def compiler(repo, cache, revision):
    core = prepare_core(repo, cache, revision)
    exe = core / ".lake/build/bin/nativeC"
    with issuer_lock(cache / "issuer-builds" / revision):
        if not exe.is_file():
            command(["lake", "build", "nativeC"], cwd=core)
    return core


def rust_driver(rustc, driver, out, library, exe, extra=()):
    command([rustc, *RUST_FLAGS, driver, "-L", out, "-l", "static=" + library, *extra, "-o", exe])


def storage_input(src, entry, out, omit_directive):
    if not omit_directive:
        return entry
    # Core unification made the storage module implicit. Carry over every
    # reachable declaration and remove only its retired import line.
    directory = out / "compiler-input"
    pending = [entry.relative_to(src)]
    copied = set()
    removed = []
    while pending:
        name = pending.pop()
        if name in copied:
            continue
        copied.add(name)
        lines = (src / name).read_text().splitlines(keepends=True)
        clean = [line for line in lines if line.strip() != "import storage"]
        if len(clean) != len(lines):
            removed.append(str(name))
        dest = directory / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text("".join(clean))
        for line in clean:
            fields = line.split()
            if len(fields) == 2 and fields[0] == "import" and fields[1].endswith(".vive"):
                pending.append(Path(os.path.normpath(name.parent / fields[1])))
    (out / "storage-spelling.json").write_text(json.dumps(sorted(removed)) + "\n")
    return directory / entry.relative_to(src) if removed else entry


def append_build(repo, src, issuer, out, octet_text, omit_directive):
    cc = os.environ.get("CC", "clang")
    cxx = os.environ.get("CXX", "clang++")
    rustc = os.environ.get("RUSTC", "rustc")
    bench = src / "bench"
    host = bench / "utf8-mutate/measure.rs"
    entry = bench / ("owned-octets/measure.vive" if octet_text else "utf8-mutate/measure.vive")
    entry = storage_input(src, entry, out, omit_directive)
    emit = [issuer / ".lake/build/bin/nativeC", "export", entry, "measure_mutation", "vive_mutation",
            "--trust-foreign-module", entry]
    (out / "unit.c").write_bytes(command(emit, env={**os.environ, "VIVE_STDLIB": str(src / "std")}))
    for name, file in [("unit", out / "unit.c"), ("meter", bench / "utf8-owned-bytes/meter.c")]:
        command([cc, *C_FLAGS, "-std=c11", "-I", issuer / "runtime", "-c", file, "-o", out / (name + ".o")])
    command(["ar", "rcs", out / "libappend.a", out / "unit.o", out / "meter.o"])
    rust_driver(rustc, host, out, "append", out / "run")

    # GNU std::string has a distinct public capacity, especially in its inline buffer.
    # The Rust observer still checks every byte and the entire untouched suffix.
    old = "assert_eq!(sample,(expected.len()*33+expected.capacity()) as u64);"
    driver = command(["git", "-C", repo, "show", FRAME_ORACLE]).decode()
    if host.read_text() != driver:
        # Earlier clients fold all bytes. The later independent observer also checks
        # each byte and the poisoned suffix directly, outside the original mark.
        (out / "verify.rs").write_text(driver)
        rust_driver(rustc, out / "verify.rs", out, "append", out / "verify")
    (out / "cpp_driver.rs").write_text(driver.replace(old, "assert!(sample >= (expected.len()*34) as u64);"))
    command([cxx, *C_FLAGS, "-std=c++17", "-Dvive_mutation=cpp_range_append", "-c",
             HERE.parent / "append_string.cpp", "-o", out / "cpp_range.o"])
    command([cxx, *C_FLAGS, "-std=c++17", "-c", HERE / "append_controls.cpp", "-o", out / "cpp_scalar.o"])
    command(["ar", "rcs", out / "libcppappend.a", out / "cpp_scalar.o", out / "cpp_range.o", out / "meter.o"])
    rust_driver(rustc, out / "cpp_driver.rs", out, "cppappend", out / "cpp", ("-l", "stdc++"))
    return emit


def map_build(src, issuer, out, omit_directive):
    cc = os.environ.get("CC", "clang")
    cxx = os.environ.get("CXX", "clang++")
    rustc = os.environ.get("RUSTC", "rustc")
    inputs = src / "bench/owned-octets"
    entry = storage_input(src, inputs / "collections.vive", out, omit_directive)
    emit = [issuer / ".lake/build/bin/nativeC", "export", entry,
            "collections", "vive_octet_collections"]
    (out / "unit.c").write_bytes(command(emit, env={**os.environ, "VIVE_STDLIB": str(src / "std")}))
    command([rustc, "--crate-type=staticlib", *RUST_FLAGS, inputs / "collection_regions.rs", "-o", out / "stock.a"])
    flags = [*C_FLAGS, "-std=c11", "-I", issuer / "runtime", "-I", out]
    host = inputs / "collection_region.c"
    command([cc, *flags, "-DVIVE_OCTET_COLLECTION", host, "-o", out / "vive"])
    command([cc, *flags, host, out / "stock.a", "-lpthread", "-ldl", "-lm", "-o", out / "rust"])
    command([cc, *flags, "-c", host, "-o", out / "observer.o"])
    command([cxx, *C_FLAGS, "-std=c++17", HERE / "map_control.cpp", out / "observer.o", "-o", out / "cpp"])
    return emit


def product(repo, cache, revision, issuer_revision, kind):
    family = "map" if kind == "map" else "append"
    target = cache / "products" / family / revision / issuer_revision
    with issuer_lock(target):
        if not target.is_dir():
            src = sources(repo, cache, revision, kind)
            issuer = compiler(repo, cache, issuer_revision)
            with tempfile.TemporaryDirectory(dir=target.parent) as temp:
                out = Path(temp) / "build"
                out.mkdir()
                omit_directive = issuer_revision == AFTER and revision != AFTER
                if family == "map":
                    emit = map_build(src, issuer, out, omit_directive)
                else:
                    emit = append_build(repo, src, issuer, out, revision.startswith("954e6dd43"), omit_directive)
                receipt = {"source": revision, "issuer": issuer_revision, "entry": str(emit[2]),
                           "source_inputs": str(src), "compiler_inputs": str(issuer), "emit": list(map(str, emit)),
                           "cc": command([os.environ.get("CC", "clang"), "--version"]).decode().splitlines()[0],
                           "cxx": command([os.environ.get("CXX", "clang++"), "--version"]).decode().splitlines()[0],
                           "rustc": command([os.environ.get("RUSTC", "rustc"), "--version"]).decode().strip()}
                (out / "product.json").write_text(json.dumps(receipt, indent=2) + "\n")
                out.rename(target)
    return target
